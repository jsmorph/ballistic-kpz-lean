module

public import KPZ.Road.Influence

@[expose] public section

namespace KPZ.Road

open MeasureTheory Real ProbabilityTheory Penalty
open scoped NNReal ENNReal Classical
noncomputable section

variable {Λ n : ℕ} {F : Inputs → ℝ} {S : Finset Point}

theorem variance_count (hΛ : 0 < Λ) (hs : S.card ≤ 10*n*(n*Λ^10)) :
    Var[∑ p ∈ S, occupied p; inputs Λ] ≤ 10*(n:ℝ)^2 := by
  have hd : 0 ≤ density Λ := by
    unfold density
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (by simp))
  have hc : (S.card:ℝ) ≤ 10*n*(n*(Λ:ℝ)^10) := by exact_mod_cast hs
  apply (variance_occupied Λ S).trans
  apply (mul_le_mul_of_nonneg_right hc hd).trans
  linarith only [mul_le_mul_of_nonneg_left (density_estimate hΛ).2 (sq_nonneg (n:ℝ))]

theorem count_lower (hΛ : 0 < Λ) (hF : Measurable F) (hr : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1)
    (hmono : ∀ ω p, p ∈ S → F ω ≤ F (setBit p true ω))
    (hh : 1/2 ≤ (inputs Λ).real {ω | (n:ℝ)*Λ^10/4 ≤ ∑ p ∈ S, influence F p ω}) :
    n/16 ≤ cov[∑ p ∈ S, occupied p, F; inputs Λ] := by
  rw [covariance_count Λ hF hr]
  have hi := integrable_finsetSum S (fun p _ => influence_integrable Λ hF hr p)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => Finset.sum_nonneg fun p hp => sub_nonneg.mpr (hmono ω p hp))
    hi ((n:ℝ)*Λ^10/4)
  have he := (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ n*Λ^10/4)).trans hm
  have hd : 0 ≤ density Λ :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by simp))
  apply le_trans _ (mul_le_mul_of_nonneg_left he hd)
  linarith only [mul_le_mul_of_nonneg_left (density_estimate hΛ).1 (Nat.cast_nonneg (α := ℝ) n)]

theorem covariance_mean_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {r : ℝ}
    (hr : 0 < r) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (h : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1)
    (hv : Var[X; μ] ≤ 10*r^2) (hc : r/16 ≤ cov[X, Y; μ]) :
    1/2560 ≤ ∫ ω, Y ω ∂μ := by
  have hb : Var[Y; μ] ≤ ∫ ω, Y ω ∂μ := by
    apply (variance_le_expectation_sq hy.aestronglyMeasurable).trans
    refine integral_mono hy.integrable_sq (hy.integrable (by norm_num)) (fun ω => ?_)
    exact pow_le_of_le_one (h ω).1 (h ω).2 (by decide)
  have hn := variance_nonneg (X - (160*r) • Y) μ
  rw [variance_sub hx (hy.const_smul _),variance_smul,covariance_smul_right] at hn
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [hn,hv,mul_le_mul_of_nonneg_left hc hr.le,mul_le_mul_of_nonneg_left hb
    (sq_nonneg r)]

theorem covariance_floor (hΛ : 0 < Λ) (hn : 0 < n) (hs : S.card ≤ 10*n*(n*Λ^10))
    (hF : Measurable F) (hr : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1)
    (hmono : ∀ ω p, p ∈ S → F ω ≤ F (setBit p true ω))
    (hh : 1/2 ≤ (inputs Λ).real {ω | ((n*Λ^10:ℕ):ℝ)/2 ≤
      ((S.filter fun p => ω.1 p.1 p.2 = false ∧ F ω + 1/2 ≤ F (setBit p true ω)).card : ℝ)}) :
    1/10000 ≤ ∫ ω, F ω ∂inputs Λ := by
  refine le_trans (by norm_num : (1:ℝ)/10000 ≤ 1/2560)
    (covariance_mean_bound (Nat.cast_pos.mpr hn)
      (memLp_finsetSum' S fun p _ => occupied_lp Λ p) (bounded_lp Λ hF hr) hr
      (variance_count hΛ hs) (count_lower hΛ hF hr hmono ?_))
  apply hh.trans
  refine measureReal_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq,Nat.cast_mul,Nat.cast_pow] at hω ⊢
  let T := S.filter fun p => ω.1 p.1 p.2 = false ∧ F ω + 1/2 ≤ F (setBit p true ω)
  have he : (T.card:ℝ) * (1/2) ≤ ∑ p ∈ T, influence F p ω := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    exact le_sub_iff_add_le'.mpr (Finset.mem_filter.mp hp).2.2
  have ht : (n:ℝ)*Λ^10/2 ≤ T.card := hω
  exact (by linarith : (n:ℝ)*Λ^10/4 ≤ ∑ p ∈ T, influence F p ω).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
      sub_nonneg.mpr (hmono ω p hp))

end
end KPZ.Road
