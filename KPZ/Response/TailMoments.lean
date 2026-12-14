module

public import KPZ.Response.Shells
public import KPZ.Response.NormBound

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℝ} {m : ℕ} {A C : ℝ}

private theorem sum_powers (hm : 0 < m) (hA : 0 < A) (hC : 0 < C) (hf : Measurable f)
    (h : ∀ u : ℝ, 1 ≤ u → μ.real {x | u^m*A < f x} ≤ C / u^(m+2)) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal ((1+2^m*C*shellSum)*A) := by
  let E (j : ℕ) := {x | ((j:ℝ)+1)^m * A < f x}
  let g (j : ℕ) := (E j).indicator (fun _ => ENNReal.ofReal (((j:ℝ)+2)^m*A))
  have he (j : ℕ) : MeasurableSet (E j) := measurableSet_lt measurable_const hf
  have hg (j : ℕ) : AEMeasurable (g j) μ := (measurable_const.indicator (he j)).aemeasurable
  have hd (x : Ω) : ENNReal.ofReal (f x) ≤ ENNReal.ofReal A + ∑' j, g j x := by
    obtain ⟨j,hj⟩ := exists_nat_ge (f x / A)
    have hx : f x ≤ ((j:ℝ)+1)^m * A := (div_le_iff₀ hA).mp (by
      exact (hj.trans (by linarith : (j:ℝ) ≤ j+1)).trans
        (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) hm.ne'))
    clear hj
    induction j with
    | zero =>
      exact (ENNReal.ofReal_le_ofReal (by simpa using hx : f x ≤ A)).trans
        (le_add_of_nonneg_right (by positivity))
    | succ j ih =>
      by_cases h' : f x ≤ ((j:ℝ)+1)^m * A
      · exact ih h'
      apply le_trans _ (le_add_of_nonneg_left (by positivity))
      apply le_trans _ (le_tsum (fun j => g j x) j)
      rw [show g j x = ENNReal.ofReal (((j:ℝ)+2)^m*A) from
        Set.indicator_of_mem (show x ∈ E j from lt_of_not_ge h') _]
      exact ENNReal.ofReal_le_ofReal (by simpa [Nat.cast_succ,add_assoc,one_add_one_eq_two] using hx)
  have hs := shell_summable.mul_left (2^m*C*A)
  have hu (j : ℕ) : (∫⁻ x, g j x ∂μ) ≤ ENNReal.ofReal (2^m*C*A * (1/((j:ℝ)+1)^2)) := by
    unfold g
    rw [lintegral_indicator_const (he j),← ofReal_measureReal (μ := μ) (s := E j),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hj : 1 ≤ (j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h₁ : (j:ℝ)+2 ≤ 2*((j:ℝ)+1) := by linarith
    apply (mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h₁ m) hA.le) (h _ hj) measureReal_nonneg
        (by positivity)).trans_eq
    rw [mul_pow,pow_add]
    field_simp
  apply (lintegral_mono hd).trans
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_tsum hg]
  apply (add_le_add le_rfl (tsum_le_tsum hu)).trans_eq
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs,tsum_mul_left,
    ← ENNReal.ofReal_add hA.le (by have := shellSum_pos; unfold shellSum at *; positivity)]
  unfold shellSum
  ring_nf

theorem norm_of_tail {p : ℝ≥0∞} {r : ℝ} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hm : 0 < m) (hm' : r*p.toReal ≤ m) (hA : 0 < A) (hC : 0 < C) (hf : Measurable f)
    (h : ∀ u : ℝ, 1 ≤ u → μ.real {x | u^r*A < |f x|} ≤ C / u^(m+2)) :
    NormBound μ f p ((1+2^m*C*shellSum)^p.toReal⁻¹ * A) := by
  have h₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq := ENNReal.toReal_pos h₀ hp'
  let g := fun x => ‖f x‖ ^ p.toReal
  have hg : Measurable g := hf.norm.pow_const _
  have hg₀ : 0 ≤ᵐ[μ] g := ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg (f x)) _
  have ht : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal
      ((1+2^m*C*shellSum)*A^p.toReal) := by
    apply sum_powers hm (by positivity) hC hg
    intro u hu
    apply le_trans _ (h u hu)
    refine measureReal_mono ?_
    intro x hx
    have hu₀ := zero_lt_one.trans_le hu
    change u^r*A < |f x|
    by_contra! h'
    have hl : g x ≤ u^m*A^p.toReal := by
      unfold g
      rw [Real.norm_eq_abs]
      apply (rpow_le_rpow (abs_nonneg _) h' hq.le).trans
      rw [Real.mul_rpow (by positivity) hA.le,← Real.rpow_mul hu₀.le,← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hu hm') (by positivity)
    exact (not_lt_of_ge hl) hx
  have hi : Integrable g μ :=
    ⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hg₀).mpr
      (ht.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(integrable_norm_rpow_iff hf.aestronglyMeasurable h₀ hp').mp hi,?_⟩
  have hs := shellSum_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hi hg₀,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ht
  rw [lpNorm_eq_integral_norm_rpow_toReal h₀ hp' hf.aestronglyMeasurable]
  apply (rpow_le_rpow (integral_nonneg_of_ae hg₀) ht (inv_nonneg.mpr hq.le)).trans_eq
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_rpow_inv hA.le hq.ne']

end Response

end
end KPZ
