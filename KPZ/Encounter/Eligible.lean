module

public import KPZ.Encounter.Prefix
public import KPZ.Response.Eligible

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration
open Response.Diameter

variable {J : Prizes} {a S t N : ℝ≥0} {A : ℝ} {x : ℤ} {ξ : Timeline}

def Slope (J : Prizes) (A : ℝ) (ω : Slice) :=
  ∀ i ∈ J.indices, ∀ z : ℤ, J.site i - 1 ≤ z → z ≤ J.site i + 1 →
    flatLevel z ω + J.reward i ≤ J.free ω + A

def Eligible (J : Prizes) (a N : ℝ≥0) (A : ℝ) (x : ℤ) (ξ : Timeline) :=
  Slope J A (ξ (0,N)) ∧
    ∃ i ∈ J.indices, ∃ k : ℕ, passageScore (J.site i) x (ξ (0,a)) = ↑k ∧
      J.free (ξ (0,N)) ≤ k + J.reward i + flatLevel x (ξ (a,N)) + A

theorem eligible_measurable (J : Prizes) (a N : ℝ≥0) (A : ℝ) (x : ℤ) :
    MeasurableSet {ξ | Eligible J a N A x ξ} := by
  simp only [Eligible,Slope,Set.ofPred_and,Set.ofPred_exists,Set.ofPred_forall]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)
  · exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter <|
      MeasurableSet.iUnion fun k =>
        ((passageScore_measurable _ _ k).preimage (measurable_pi_apply _)).inter
          (measurableSet_le (by fun_prop) (by fun_prop))

structure Code (J : Prizes) where
  P : ℕ
  C : Box → ℝ
  v : Box → History
  shift : ∀ B, ∀ i ∈ J.indices, (P:ℝ) + B.card ≤ J.reward i + C B
  bound : ∀ B, Encodes J J.indices P (C B) (v B)

theorem has_code (J : Prizes) : Nonempty (Code J) := by
  obtain ⟨P,C,v,h⟩ := encode J
  exact ⟨⟨P,C,v,fun B => (h B).1,fun B => (h B).2⟩⟩

theorem Code.best_bound (c : Code J) {ω : Slice} (hd : ∀ i, FiniteDepth ω i)
    (h : Slope J A ω) :
    ∀ᶠ B : Box in atTop, (best (c.v B ++ ω B) 0:ℝ) ≤ J.free ω + c.C B + A := by
  have he : ∀ᶠ B : Box in atTop, ∀ x ∈ window 0 c.P, seed x ω ≤ B.card := by
    refine (eventually_all_finset _).mpr ?_
    intro x _
    filter_upwards [eventually_ge_atTop (window 0 (seed x ω))] with B hB
    apply le_trans _ (Finset.card_le_card hB)
    rw [window_card]
    omega
  filter_upwards [he] with B hB
  obtain ⟨w,hw,hw'⟩ := best_attained (c.v B ++ ω B) 0
  obtain ⟨u,v,rfl,hu,hv⟩ := hw.split
  rw [hw',score_append,Nat.cast_add]
  have hf : (score v:ℝ) ≤ flatLevel (endpoint 0 u) ω :=
    Nat.cast_le.mpr (hv.le_best.trans ((hd _).le_seed B))
  rcases (c.bound B).upper _ hu with ⟨hu',he⟩|⟨i,hi,h₁,h₂,hu'⟩
  · obtain ⟨i,hi⟩ := J.nonempty
    have hl := hB (endpoint 0 u) (by rwa [mem_window,sub_zero])
    have hu'' : (score u:ℝ) ≤ c.P := Nat.cast_le.mpr hu'
    have hv' : (score v:ℝ) ≤ B.card := hf.trans (Nat.cast_le.mpr hl)
    have h₀ : 0 ≤ flatLevel (J.site i) ω := Nat.cast_nonneg _
    linarith only [hu'',hv',c.shift B i hi,h i hi _ (sub_le_self _ (by norm_num))
      (le_add_of_nonneg_right (by norm_num)),h₀]
  · linarith only [hf,hu',h i hi _ h₁ h₂]


def Code.extend (c : Code J) (B : Box) (r : Triple) : Triple :=
  (c.v B ++ r.1,r.2)

theorem Code.through_path (c : Code J) (hN : a+S ≤ N) (hA : 2*A+1 ≤ beta t/2) :
    ∀ᵐ ξ ∂process, ∀ x w, Eligible J a N A x ξ → FollowsFree a S N x ξ w →
      ∀ᶠ B : Box in atTop, through (c.extend B (three B a (a+S) N ξ)) (beta t) x w := by
  have h₁ := a.coe_nonneg
  have h₂ := NNReal.coe_le_coe.mpr (le_add_of_nonneg_right S.coe_nonneg : a ≤ a+S)
  have h₃ := NNReal.coe_le_coe.mpr hN
  filter_upwards [concat h₁ h₂,concat (h₁.trans h₂) h₃,cut_consistent 0 a,
    cut_depth 0 a,cut_consistent (a+S:ℝ≥0) N,cut_depth (a+S:ℝ≥0) N,cut_depth 0 N]
    with ξ hj hk h₄ h₅ h₆ h₇ hd x w he hw
  obtain ⟨hs,i,hi,k,hk',he⟩ := he
  obtain ⟨u,hu,hu',hsu⟩ := Segment.attained h₄ (h₅ _) hk'
  obtain ⟨y,hy⟩ := freeEnd_exists (h₇ (endpoint x w))
  obtain ⟨v,hv,_,hsv⟩ := Segment.attained h₆ (h₇ _) hy
  filter_upwards [hu,hw.1,hv,c.best_bound hd hs] with B hp hq hr hbest
  obtain ⟨p,pp,ep,sp⟩ := (c.bound B).lower i hi
  refine ⟨hq,p++u,v,pp.append (by rw [ep]; exact hp),by rw [endpoint_append,ep,hu'],hr,?_⟩
  rw [hk,hj] at hbest he
  simp only [three,Code.extend,KPZ.join,List.append_assoc] at hbest he ⊢
  apply hbest.trans
  have hl := Nat.cast_le (α := ℝ) |>.mpr hw.2
  rw [Nat.cast_add] at hl
  simp only [score_append,Nat.cast_add,hsu,hsv]
  rw [flatLevel] at he
  linarith only [hA,he,hl,sp]

end
end KPZ.Encounter
