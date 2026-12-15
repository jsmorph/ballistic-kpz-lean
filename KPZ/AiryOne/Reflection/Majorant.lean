module

public import KPZ.AiryOne.Reflection.Variance

@[expose] public section

namespace KPZ.AiryOne.Reflection

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped Classical NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint


def rate (δ : ℝ) (n : ℕ) : ℝ := (δ/2) * radius n

def penalty (L δ : ℝ) (n : ℕ) (i : (flat n).sites) (w : wedgeGrid (flat n) → ℝ) :=
  2 * exp (-δ * (rate δ n - L)) * exp (-rate δ n * w (scatterSite (flat n) i))

def majorant (L δ : ℝ) (n : ℕ) (w : wedgeGrid (flat n) → ℝ) :=
  ∑ i : (flat n).sites, penalty L δ n i w

variable (L δ : ℝ) (n : ℕ)

theorem majorant_nonneg (w : wedgeGrid (flat n) → ℝ) : 0 ≤ majorant L δ n w :=
  Finset.sum_nonneg fun _ _ => by unfold penalty; positivity

theorem integrable_penalty (i : (flat n).sites) :
    Integrable (penalty L δ n i) (gridGaussian (wedgeGrid (flat n))) :=
  (integrable_exp _ _).const_mul _

theorem integrable_majorant :
    Integrable (majorant L δ n) (gridGaussian (wedgeGrid (flat n))) :=
  integrable_finsetSum _ fun i _ => integrable_penalty _ _ _ i

theorem integral_penalty (i : (flat n).sites) :
    (∫ w, penalty L δ n i w ∂gridGaussian (wedgeGrid (flat n))) ≤
      2 * exp (δ * L) * exp (-(δ^2 / 4 * radius n)) := by
  unfold penalty
  rw [integral_const_mul,integral_exp,mul_assoc,mul_assoc (2:ℝ),← exp_add,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) zero_lt_two.le
  have h := mul_le_mul_of_nonneg_right (variance (scatterSite (flat n) i))
    (sq_nonneg (-rate δ n))
  apply le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right h zero_lt_two.le))
  have hn := (radius_pos n).ne'
  unfold rate
  field_simp
  exact le_of_eq (by ring)

theorem integral_majorant :
    (∫ w, majorant L δ n w ∂gridGaussian (wedgeGrid (flat n))) ≤
      6 * exp (δ*L) * (radius n ^ 2 * exp (-(δ^2/4 * radius n))) := by
  unfold majorant
  rw [integral_finsetSum _ (fun i _ => integrable_penalty L δ n i)]
  refine (Finset.sum_le_sum (fun i _ => integral_penalty L δ n i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe]
  have hc : ((flat n).sites.card:ℝ) ≤ 3 * radius n ^ 2 := by
    nlinarith [card_bound n,radius_ge n]
  apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity))
  exact le_of_eq (by ring)

variable {δ}

theorem majorant_limit (hδ : 0 < δ) :
    Tendsto (fun n => ∫ w, majorant L δ n w ∂gridGaussian (wedgeGrid (flat n))) atTop (𝓝 0) := by
  let a := δ^2 / 4
  have ha : 0 < a := by unfold a; positivity
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (radius_limit.const_mul_atTop ha)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun n => integral_nonneg (majorant_nonneg _ _ n)) (integral_majorant L δ)
  convert ht.const_mul (6 * exp (δ * L) / a^2) using 1
  · ext n
    simp only [Function.comp_apply]
    change 6 * exp (δ*L) * (radius n ^ 2 * exp (-(a * radius n))) = _
    field_simp
  simp

end
end KPZ.AiryOne.Reflection
