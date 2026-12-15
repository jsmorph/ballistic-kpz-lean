module

public import KPZ.Response.BlockLaw

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields

namespace Diameter

variable {a S t N : ℝ≥0} {A : ℝ} {n R : ℕ} {x z : ℤ} {w : List Move}

/-- A point on the cut admitting a free continuation within A of the optimum. -/
def Eligible (a N : ℝ≥0) (A : ℝ) (x : ℤ) (ξ : Timeline) : Prop :=
  ∃ k : ℕ, passageScore 0 x (ξ (0,a)) = ↑k ∧
    (seed 0 (ξ (0,N)):ℝ) ≤ k + (seed x (ξ (a,N)):ℝ) + A

theorem eligible_measurable (a N : ℝ≥0) (A : ℝ) (x : ℤ) :
    MeasurableSet {ξ | Eligible a N A x ξ} := by
  simp only [Eligible,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun k =>
    ((passageScore_measurable _ _ k).preimage (measurable_pi_apply _)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))

def FollowsFree (a S N : ℝ≥0) (x : ℤ) (ξ : Timeline) (w : List Move) : Prop :=
  Segment (ξ (a,↑(a+S))) x w ∧
  seed x (ξ (a,N)) ≤ score w + seed (endpoint x w) (ξ (↑(a+S),N))

theorem eligible_through (hN : a+S ≤ N) (hA : A ≤ beta t/2) :
    ∀ᵐ ξ ∂process, ∀ x w, Eligible a N A x ξ → FollowsFree a S N x ξ w →
      ∀ᶠ B : Box in atTop, through (three B a (a+S) N ξ) (beta t) x w := by
  have h₁ := a.coe_nonneg
  have h₂ := NNReal.coe_le_coe.mpr (le_add_of_nonneg_right S.coe_nonneg : a ≤ a+S)
  have h₃ := NNReal.coe_le_coe.mpr hN
  filter_upwards [concat h₁ h₂,concat (h₁.trans h₂) h₃,cut_consistent 0 a,
    cut_depth 0 a,cut_consistent (a+S:ℝ≥0) N,cut_depth (a+S:ℝ≥0) N,cut_depth 0 N]
    with ξ hj hk h₄ h₅ h₆ h₇ hd x w he hw
  obtain ⟨k,hk',hs⟩ := he
  obtain ⟨u,hu,hu',hsu⟩ := Segment.attained h₄ (h₅ 0) hk'
  obtain ⟨y,hy⟩ := freeEnd_exists (h₇ (endpoint x w))
  obtain ⟨v,hv,_,hsv⟩ := Segment.attained h₆ (h₇ _) hy
  filter_upwards [hu,hw.1,hv] with B hp hq hr
  refine ⟨hq,u,v,hp,hu',hr,?_⟩
  have hf : (best (ξ (0,a) B ++ ξ (a,↑(a+S)) B ++ ξ (↑(a+S),N) B) 0:ℝ) ≤
      seed 0 (ξ (0,N)) := by
    have hh := (hd 0).le_seed B
    rw [hk,hj] at hh
    rw [hk,hj]
    exact Nat.cast_le.mpr hh
  apply hf.trans
  have hl := Nat.cast_le (α := ℝ) |>.mpr hw.2
  rw [Nat.cast_add] at hl
  rw [score_append,score_append,Nat.cast_add,Nat.cast_add,hsu,hsv]
  linarith only [hA,hs,hl]

theorem eventually_outside (h : ∀ y, visits x w y → y ∉ window z R) :
    ∀ᶠ B : Box in atTop, inside (B \ window z R) x w := by
  have hi : inside (window 0 (x.natAbs + w.length)) x w :=
    inside.of_length (by intro i hi; rw [mem_window] at hi ⊢; omega)
  filter_upwards [eventually_ge_atTop (window 0 (x.natAbs+w.length))] with B hB
  apply inside.of_visits
  exact fun y hy => Finset.mem_sdiff.mpr ⟨hB (hy.mem hi),h y hy⟩

def dividedPaths (a S N : ℝ≥0) (A E : ℝ) (z : ℤ) (R : ℕ) :=
  {ξ : Timeline | (∃ x w, Eligible a N A x ξ ∧ FollowsFree a S N x ξ w ∧
    inside (window z R) x w ∧ speed*S-E ≤ score w) ∧
    ∃ y v, Eligible a N A y ξ ∧ FollowsFree a S N y ξ v ∧
    ∀ i, visits y v i → i ∉ window z (2*R)}

theorem divided_limit (hN : a+S ≤ N) (hS : S = n*t) (hA : A ≤ beta t/2)
    (z : ℤ) (R : ℕ) :
    ∀ᵐ ξ ∂process, ξ ∈ dividedPaths a S N A (n*beta t) z R →
      ∀ᶠ B : Box in atTop, three B a (a+S) N ξ ∈ divided B t n z R := by
  filter_upwards [eligible_through hN hA] with ξ h
  rintro ⟨⟨x,w,h₁,h₂,h₃,h₄⟩,y,v,h₅,h₆,h₇⟩
  filter_upwards [h _ _ h₁ h₂,h _ _ h₅ h₆,eventually_outside h₇] with B hx hy hv
  refine ⟨⟨x,w,hx,h₃,?_⟩,y,v,hy,hv⟩
  rw [hS,NNReal.coe_mul,NNReal.coe_natCast] at h₄
  linarith only [h₄]

/-- The two-path bound for the original process, uniform in the time of
the cut, the total horizon, and the center of the deleted interval. -/
theorem divided_paths (ha : AngularContraction) (hg : BetaGrowth) (hk : LocalKernel 0.99) :
    ∃ p : ℝ, ∃ L : ℕ, 0 < p ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ {n R : ℕ} {a S N : ℝ≥0} {A : ℝ}, 0 < n → 0 < a → a+S ≤ N → S = n*t →
      A ≤ beta t/2 → (L+1)*cellSize t ≤ R → ∀ z : ℤ,
        process.real (dividedPaths a S N A (n*beta t) z R) ≤ Ramp.error t p n R L := by
  obtain ⟨p,L,hp,h⟩ := Force.separation ha hg hk
  refine ⟨p,L,hp,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t h ht n R a S N A hn ha hN hS hA hR z
  have hs : 0 < S := hS.symm ▸ (by positivity : 0 < (n:ℝ≥0)*t)
  refine eventual_bound (V := fun B => {ξ | three B a (a+S) N ξ ∈ divided B t n z R})
    ?_ (divided_limit hN hS hA z R)
  filter_upwards [eventually_ge_atTop (window z (2*R))] with B hB
  exact divided_bound (t := t) (n := n) (R := R) (z := z) ha (lt_add_of_pos_right a hs)
    hN (by rwa [add_tsub_cancel_left]) B (h (B := B) (z := z) hn hR hB)

end Diameter

end Response

end
end KPZ
