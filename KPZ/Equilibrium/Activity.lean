module

public import KPZ.Equilibrium.Symmetry
public import KPZ.Arrival

@[expose] public section

namespace KPZ.Equilibrium

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Real

theorem rings_prob_lower (i : ℤ) : exp (-1) ≤ (clocks 1).real (rings i) := by
  have h := (single_clock i 1).measureReal_preimage
    (measurableSet_singleton 1).nullMeasurableSet
  rw [poissonMeasure_real_singleton] at h
  simp only [NNReal.coe_one,one_pow,Nat.factorial_one,Nat.cast_one,div_one,mul_one] at h
  rw [← h]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  have he : best (ω {i}) i = 1 := hω
  simp [rings,he]

theorem flow_hit {ω : Slice} (hc : Consistent ω) (hω : Regular ω) {i : ℤ} (h : ω ∈ rings i)
    (f : Profile) : prospective f i ≤ flow f ω i := by
  have hmem : i ∈ ω {i} := by
    by_contra hm
    have he : best (ω {i}) i = 0 := by
      have h₀ := evolve_miss (0 : Profile) (ω {i}).reverse
        (x := i) (by simpa)
      rw [evolve_flat,Pi.zero_apply] at h₀
      simpa [best] using h₀
    simp [rings,he] at h
  obtain ⟨B,hB,hf⟩ := ((eventually_ge_atTop ({i} : Box)).and (stabilizes hω i)).exists
  rw [← hf]
  exact evolve_hit _ _ ((hc.sublist hB).mem hmem)

theorem flow_miss {ω : Slice} (hc : Consistent ω) (hω : Regular ω) {i : ℤ} (h : ω ∉ rings i)
    (f : Profile) : flow f ω i = f i := by
  obtain ⟨B,hB⟩ := (stabilizes hω i).exists
  rw [← hB]
  exact evolve_miss _ _ (fun hi => h (rings_of_mem hc hi))

theorem growth_controls_jump (i : ℤ) (y : Profile) (a : ℝ)
    (ha : a ≤ ((prospective (pin y) i : ℤ) : ℝ) - (pin y i : ℝ))
    (hi : Integrable (rise i y) (clocks 1)) :
    exp (-1) * max 0 a ≤ ∫ ω, rise i y ω ∂clocks 1 := by
  have hc : 0 ≤ max 0 a := le_max_left _ _
  apply (mul_le_mul_of_nonneg_right (rings_prob_lower i) hc).trans
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator (measurable_rings i)]
  apply integral_mono_ae ((integrable_const _).indicator (measurable_rings i)) hi
  filter_upwards [clocks_consistent 1,regular_ae 1] with ω home hω
  by_cases hm : ω ∈ rings i
  · rw [Set.indicator_of_mem hm]
    refine max_le (rise_nonneg hω i y) (ha.trans ?_)
    rw [rise,Int.cast_sub]
    exact sub_le_sub (Int.cast_le.mpr (flow_hit home hω hm _)) le_rfl
  rw [Set.indicator_of_notMem hm]
  exact rise_nonneg hω i y

theorem growth_controls_slope (i : ℤ) (y : Profile)
    (hi : Integrable (rise i y) (clocks 1)) (hj : Integrable (rise (i-1) y) (clocks 1)) :
    exp (-1) * |(y i : ℝ)| ≤
      (∫ ω, rise i y ω ∂clocks 1) + ∫ ω, rise (i-1) y ω ∂clocks 1 := by
  have he : pin y i - pin y (i-1) = y i := congrFun (gradient_pin y) i
  have hl : -y i ≤ prospective (pin y) i - pin y i := by unfold prospective; omega
  have hu : y i ≤ prospective (pin y) (i-1) - pin y (i-1) := by
    unfold prospective
    rw [sub_add_cancel]
    omega
  have h₁ := growth_controls_jump i y (-(y i : ℝ)) (by exact_mod_cast hl) hi
  have h₂ := growth_controls_jump (i-1) y (y i : ℝ) (by exact_mod_cast hu) hj
  have h : |(y i : ℝ)| = max 0 (-(y i : ℝ)) + max 0 (y i : ℝ) := by
    rcases le_total (y i : ℝ) 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right (neg_nonneg.mpr h),max_eq_left h,add_zero]
    rw [abs_of_nonneg h,max_eq_left (neg_nonpos.mpr h),max_eq_right h,zero_add]
  rw [h,mul_add]
  exact add_le_add h₁ h₂

@[fun_prop] theorem continuous_coordinate (i : ℤ) : Continuous fun y : Profile => (y i : ℝ) :=
  (continuous_of_discreteTopology (f := (Int.cast : ℤ → ℝ))).comp (continuous_apply i)

theorem slope_moment_bound {μ : Measure Profile} [IsProbabilityMeasure μ] (i : ℤ)
    (hi : Integrable (fun p => rise i p.1 p.2) (μ.prod (clocks 1)))
    (hj : Integrable (fun p => rise (i-1) p.1 p.2) (μ.prod (clocks 1))) :
    Integrable (fun y => (y i : ℝ)) μ ∧
      exp (-1) * (∫ y, |(y i : ℝ)| ∂μ) ≤
        (∫ p, rise i p.1 p.2 ∂μ.prod (clocks 1)) + ∫ p, rise (i-1) p.1 p.2 ∂μ.prod (clocks 1) := by
  have h := hi.integral_prod_left.add hj.integral_prod_left
  have he : ∀ᵐ y ∂μ, exp (-1) * |(y i : ℝ)| ≤
      (∫ ω, rise i y ω ∂clocks 1) + ∫ ω, rise (i-1) y ω ∂clocks 1 := by
    filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with y hy hz
    exact growth_controls_slope i y hy hz
  have hI : Integrable (fun y => (y i : ℝ)) μ := by
    apply (h.div_const (exp (-1))).mono' (continuous_coordinate i).aestronglyMeasurable
    filter_upwards [he] with y hy
    rw [Real.norm_eq_abs,le_div_iff₀ (exp_pos _),mul_comm]
    exact hy
  refine ⟨hI,?_⟩
  rw [integral_prod _ hi,integral_prod _ hj,← integral_add hi.integral_prod_left hj.integral_prod_left,
    ← integral_const_mul]
  exact integral_mono_ae (hI.abs.const_mul _) h he

theorem flat_slope_bound (s : ℝ≥0) (i : ℤ) :
    Integrable (fun y => (y i : ℝ)) (flatLaw s) ∧
      exp (-1) * (∫ y, |(y i : ℝ)| ∂flatLaw s) ≤ 2 * (mean (s+1) - mean s) := by
  have h := slope_moment_bound i (flat_growth_integrable s 1 i) (flat_growth_integrable s 1 (i-1))
  rw [flat_growth,flat_growth,← two_mul] at h
  exact h

end
end KPZ.Equilibrium
