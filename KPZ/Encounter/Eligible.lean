module

public import KPZ.Response.Prizes
public import KPZ.Response.Eligible

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration
open Response.Diameter

variable {a S t N : ℝ≥0} {A : ℝ}

def Eligible (J : Prizes) (a N : ℝ≥0) (A : ℝ) (x : ℤ) (ξ : Timeline) :=
  ∃ i ∈ J.indices, ∃ k : ℕ, passageScore (J.site i) x (ξ (0,a)) = ↑k ∧
    J.free (ξ (0,N)) ≤ k + J.reward i + flatLevel x (ξ (a,N)) + A

theorem eligible_measurable (J : Prizes) (a N : ℝ≥0) (A : ℝ) (x : ℤ) :
    MeasurableSet {ξ | Eligible J a N A x ξ} := by
  simp only [Eligible,Set.ofPred_and,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter <|
    MeasurableSet.iUnion fun k =>
      ((passageScore_measurable _ _ k).preimage (measurable_pi_apply _)).inter
        (measurableSet_le (by fun_prop) (by fun_prop))

def topReward (J : Prizes) := J.indices.sup' J.nonempty J.reward

/-- Subtracting the largest starting reward makes the zero alternative
in the cylinder prices redundant. -/
def prices (J : Prizes) : Ramp.Prices where
  pay x _ p := ∃ i ∈ J.indices, x = J.site i ∧ p = J.reward i - topReward J
  bounded := by
    refine ⟨0,le_rfl,?_⟩
    rintro _ _ _ ⟨i,hi,_,rfl⟩
    exact sub_nonpos.mpr (Finset.le_sup' _ hi)

theorem prices_bound (J : Prizes) {ω : Slice} (hd : ∀ i, FiniteDepth ω i) (B : Box) :
    (prices J).maximum (ω B) ≤ J.free ω - topReward J := by
  apply Ramp.Prices.upper
  · apply sub_nonneg.mpr
    exact Finset.sup'_le _ _ fun i hi =>
      (le_add_of_nonneg_left (show 0 ≤ flatLevel (J.site i) ω from Nat.cast_nonneg _)).trans
        (Prizes.le_free (J := J) hi ω)
  rintro _ w _ ⟨i,hi,rfl,rfl⟩ hw
  have hh : (score w:ℝ) ≤ flatLevel (J.site i) ω :=
    Nat.cast_le.mpr (hw.le_best.trans ((hd _).le_seed B))
  linarith only [hh,Prizes.le_free (J := J) hi ω]

def through (J : Prizes) (r : Triple) (A : ℝ) (x : ℤ) (w : List Move) : Prop :=
  let P := (prices J).sub r.1 r.2.2
  Path r.2.1 x w ∧ ∃ p, P.pay x (endpoint x w) p ∧ P.maximum r.2.1 ≤ p + score w + A/2

theorem through_path (J : Prizes) (hN : a+S ≤ N) (hA : A ≤ beta t/2) :
    ∀ᵐ ξ ∂process, ∀ x w, Eligible J a N A x ξ → FollowsFree a S N x ξ w →
      ∀ᶠ B : Box in atTop, through J (three B a (a+S) N ξ) (beta t) x w := by
  have h₁ := a.coe_nonneg
  have h₂ := NNReal.coe_le_coe.mpr (le_add_of_nonneg_right S.coe_nonneg : a ≤ a+S)
  have h₃ := NNReal.coe_le_coe.mpr hN
  filter_upwards [concat h₁ h₂,concat (h₁.trans h₂) h₃,cut_consistent 0 a,
    cut_depth 0 a,cut_consistent (a+S:ℝ≥0) N,cut_depth (a+S:ℝ≥0) N,cut_depth 0 N]
    with ξ hj hk h₄ h₅ h₆ h₇ hd x w he hw
  obtain ⟨i,hi,k,hk',he⟩ := he
  obtain ⟨u,hu,hu',hsu⟩ := Segment.attained h₄ (h₅ _) hk'
  obtain ⟨y,hy⟩ := freeEnd_exists (h₇ (endpoint x w))
  obtain ⟨v,hv,_,hsv⟩ := Segment.attained h₆ (h₇ _) hy
  filter_upwards [hu,hw.1,hv] with B hp hq hr
  refine ⟨hq,J.reward i-topReward J+score u+score v,
    ⟨J.site i,u,v,_,⟨i,hi,rfl,rfl⟩,hp,hu',hr,rfl⟩,?_⟩
  rw [Ramp.Prices.maximum_sub]
  have hbest := prices_bound J hd B
  rw [hk,hj] at hbest he
  apply hbest.trans
  have hl := Nat.cast_le (α := ℝ) |>.mpr hw.2
  rw [Nat.cast_add] at hl
  rw [hsu,hsv]
  rw [flatLevel] at he
  linarith only [hA,he,hl]

end
end KPZ.Encounter
