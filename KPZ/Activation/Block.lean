module

public import KPZ.Activation.Threshold
public import KPZ.Activation.Family

@[expose] public section

namespace KPZ.Activation

open MeasureTheory ProbabilityTheory Set Penalty Road Local
open scoped Classical
noncomputable section

variable {Λ : ℕ} {S T : Set Point} {F G : Inputs → ℝ} {i : Point}


variable {ι : Type*} {J : Finset ι} {B R : ι → Set Point} {A : ι → Inputs → ℝ}
  {C D r : ℝ}

def tally (Λ : ℕ) (J : Finset ι) (B : ι → Set Point) (A : ι → Inputs → ℝ) (G : Inputs → ℝ)
    (r : ℝ) (ω : Inputs) := ∑ j ∈ J, opportunity Λ (B j) (A j) G (threshold r) ω

theorem tally_int (ha : ∀ j ∈ J, UnitTest (A j)) (hg : UnitTest G) (Λ : ℕ)
    (B : ι → Set Point) (r : ℝ) : Integrable (tally Λ J B A G r) (inputs Λ) :=
  integrable_finsetSum _ fun j hj => (unit_opportunity (ha j hj) hg Λ _ _).int Λ

theorem count_le (ha : ∀ j ∈ J, UnitTest (A j)) (hg : UnitTest G)
    {I : Finset ι} (hi : I ⊆ J) {ω : Inputs} (he : G ω = 0)
    (hp : ∀ j ∈ I, threshold r ≤ avg Λ (B j) (A j) ω)
    (hs : ∀ j ∈ I, ∀ η, A j (resample (B j) ω η) ≠ 0 → G (resample (B j) ω η) = 1) :
    (I.card:ℝ) ≤ tally Λ J B A G r ω := by
  unfold tally
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hi fun j hj _ =>
    ((unit_opportunity (ha j hj) hg Λ _ _).bounds _).1)
  have h (j) (hj : j ∈ I) : opportunity Λ (B j) (A j) G (threshold r) ω = 1 :=
    opportunity_eq_one he (hp j hj) (hs j hj)
  rw [Finset.sum_congr rfl h]
  simp

theorem block (ha : ∀ j ∈ J, UnitTest (A j)) (hg : UnitTest G)
    (hu : ∀ j ∈ J, Uses (R j) (A j)) (hd : (J : Set ι).PairwiseDisjoint R)
    (hb : ∀ j ∈ J, (B j).Finite) (hi : ∀ j ∈ J, Increasing (B j) (A j))
    (hv : ∀ j ∈ J, Increasing (B j) G)
    (hr : 0 < r) (hD : 0 ≤ D) (hc : J.card ≤ (C*D)^2)
    (hp : (∫ ω, G ω ∂inputs Λ) ≤ C^2 / r) :
    (∫ ω, tally Λ J B A G r ω ∂inputs Λ) ≤ C^2 * D * threshold r := by
  apply le_of_mul_le_mul_left _ (threshold_pos hr)
  refine (family_bound ha hg hu hd hb hi hv Λ (threshold r)).trans ?_
  have he : threshold r * (C^2 * D * threshold r) = C^2*D / Real.sqrt r := by
    rw [eq_div_iff (by positivity)]
    calc
      _ = C^2 * D * (threshold r ^ 2 * Real.sqrt r) := by ring
      _ = _ := by rw [threshold_sq hr,mul_one]
  rw [he,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  apply (mul_le_mul hc hp (integral_nonneg fun ω => (hg.bounds ω).1) (sq_nonneg _)).trans_eq
  rw [div_pow,Real.sq_sqrt hr.le]
  ring

end
end KPZ.Activation
