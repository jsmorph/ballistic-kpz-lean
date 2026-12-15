module

public import KPZ.Centered.Median

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real ProbabilityTheory

theorem mean_close {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) (hl : MemLp f 2 ν) {m r p : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hp' : p ≤ 1/2)
    (ht : ν.real {x | r < |f x-m|} ≤ p) (hv : p * (∫ x, f x ^ 2 ∂ν) ≤ r^2) :
    |(∫ x, f x ∂ν) - m| ≤ 4*r := by
  let b := ∫ x, f x ∂ν
  let A := {x | r < |f x-m|}
  have hm : MeasurableSet A := measurableSet_lt measurable_const (by simpa only [Real.norm_eq_abs] using (hf.sub_const m).norm)
  have hi := hl.integrable (by norm_num)
  have hs : Integrable (fun x => (f x-b)^2) ν := (hl.sub (memLp_const b)).integrable_sq
  have he : p * (∫ x, (f x-b)^2 ∂ν) ≤ r^2 := by
    unfold b
    rw [← variance_eq_integral hf.aemeasurable]
    exact (mul_le_mul_of_nonneg_left
      (variance_le_expectation_sq hf.aestronglyMeasurable) hp.le).trans hv
  let d := r^2/p+2*r*|b-m|
  have hd : 0 ≤ d := by unfold d; positivity
  have hpoint (x : Ω) : 2*r*|f x-m| ≤
      2*r^2 + p*(f x-b)^2 + d * A.indicator 1 x := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx,Pi.one_apply,mul_one]
      have hy : 2*r*|f x-b| ≤ p*(f x-b)^2+r^2/p := by
        apply le_of_mul_le_mul_left _ hp
        rw [mul_add p _ (_/p),mul_div_cancel₀ _ hp.ne']
        nlinarith only [sq_nonneg (p*|f x-b|-r),congrArg (fun z => p^2*z) (sq_abs (f x-b))]
      unfold d
      nlinarith only [mul_le_mul_of_nonneg_left (abs_sub_le (f x) b m) hr.le,hy,sq_nonneg r]
    rw [Set.indicator_of_notMem hx,mul_zero,add_zero]
    exact le_add_of_le_of_nonneg (by
      have h : |f x-m| ≤ r := le_of_not_gt hx
      nlinarith) (by positivity)
  have hA : Integrable (A.indicator (1 : Ω → ℝ)) ν :=
    (integrable_const (1:ℝ)).indicator hm
  have hu := integral_mono (((hi.sub (integrable_const m)).abs).const_mul (2*r))
    (((integrable_const (2*r^2)).add (hs.const_mul p)).add (hA.const_mul d)) hpoint
  rw [integral_add' ((integrable_const _).add (hs.const_mul p)) (hA.const_mul d),
    integral_add' (integrable_const _) (hs.const_mul p)] at hu
  simp only [integral_const_mul,integral_const,Pi.sub_apply,integral_indicator_one hm,probReal_univ,one_smul]
    at hu
  have hw : |b-m| ≤ ∫ x, |f x-m| ∂ν := by
    have hh := abs_integral_le_integral_abs (μ := ν) (f := fun x => f x-m)
    rwa [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at hh
  have hd' : d * ν.real A ≤ r^2 + r*|b-m| := by
    apply (mul_le_mul_of_nonneg_left ht hd).trans
    unfold d
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    nlinarith only [mul_le_mul_of_nonneg_left hp' (show 0 ≤ r*|b-m| by positivity)]
  change |b-m| ≤ _
  apply le_of_mul_le_mul_left _ hr
  linarith only [he,hu,hd',mul_le_mul_of_nonneg_left hw hr.le]

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] {F : (ι → X) → ℝ} {G : Set (ι → X)}
  {M u : ℝ} (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]

theorem Budget.exponential (hg : Budget F G M) (hG : MeasurableSet G)
    (hM : 0 < M) (hf : Measurable F) (hl : MemLp F 2 (Measure.pi μ))
    (hu : 1 ≤ u) (hu' : 3*exp (-u) ≤ 1/2)
    (he : 32 * Fintype.card ι * (Measure.pi μ).real Gᶜ ≤ exp (-u))
    (hv : 3*exp (-u) * (∫ x, F x ^ 2 ∂Measure.pi μ) ≤ M^2) :
    (Measure.pi μ).real {x | 80*u*M < |F x-(∫ y, F y ∂Measure.pi μ)|} ≤ 3*exp (-u) := by
  obtain ⟨m,hm⟩ := hg.median μ hG hM hf (hl.integrable (by norm_num))
  let k := ⌈2*u⌉₊
  have hu₀ := zero_lt_one.trans_le hu
  have hk : exp (-(k:ℝ)/2) ≤ exp (-u) :=
    exp_le_exp.mpr (by dsimp [k]; linarith [Nat.le_ceil (2*u)])
  have hk' : (k:ℝ) < 2*u+1 := Nat.ceil_lt_add_one (by positivity)
  have ht : (Measure.pi μ).real {x | 16*u*M < |F x-m|} ≤ 3*exp (-u) := by
    apply le_trans _ ((hm k).trans (by linarith))
    exact measureReal_mono (fun x hx =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hM.le) hx)
  have hv' : M ≤ 16*u*M := le_mul_of_one_le_left hM.le (by linarith)
  have hb := mean_close hf hl (by positivity : 0 < 16*u*M) (by positivity) hu' ht
    (hv.trans (pow_le_pow_left₀ hM.le hv' 2))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ht
  intro x hx
  change 80*u*M < |F x-(∫ y, F y ∂Measure.pi μ)| at hx
  change 16*u*M < |F x-m|
  rw [abs_sub_comm] at hb
  linarith [abs_sub_le (F x) m (∫ y, F y ∂Measure.pi μ)]

end
end KPZ.Centered
