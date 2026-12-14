module

public import KPZ.Equilibrium.LocalTests

@[expose] public section

namespace KPZ.Equilibrium

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {π : ProbabilityMeasure Profile} {φ : ℕ → ℕ}

theorem Limit.local_test (h : Limit π φ) {B : Box} {F : Test} (hF : LocalOn B F) (t : ℝ≥0) :
    (∫ p, F (advance p.1 p.2) ∂(π : Measure Profile).prod (clocks t)) =
      ∫ y, F y ∂(π : Measure Profile) := by
  have ht : Tendsto (fun n => readings F (φ n) t) atTop
      (𝓝 (∫ p, F (advance p.1 p.2) ∂(π : Measure Profile).prod (clocks t))) := h.after t F
  have hz : Tendsto (fun n => readings F (φ n) 0) atTop
      (𝓝 (∫ y, F y ∂(π : Measure Profile))) :=
    (h.test F).congr (fun n => (readings_zero _ _).symm)
  have ha := (((gridSize_limit.const_div_atTop 1).const_mul 2).const_mul (B.card : ℝ)).const_mul
    (2 * ‖F‖)
  have hb := (gridCeil_ratio t).const_mul (2 * ‖F‖)
  have hl := (ha.add hb).comp h.subsequence.tendsto_atTop
  simp only [mul_zero,add_zero] at hl
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto' (ht.sub hz).norm hl
  intro n
  apply le_trans _ (add_le_add (hF.readings_change (φ n) t) (rounded_boundary F (φ n) t))
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

def truncate (n : ℕ) (y : Profile) : Profile := fun i => if i.natAbs ≤ n then y i else 0

theorem continuous_truncate (n : ℕ) : Continuous (truncate n) := by
  apply continuous_pi
  intro i
  by_cases h : i.natAbs ≤ n
  · simp only [truncate,ite_eq_left h]
    exact continuous_apply _
  simp only [truncate,ite_eq_right h]
  exact continuous_const

def localize (F : Test) (n : ℕ) := F.compContinuous ⟨truncate n,continuous_truncate n⟩

theorem localize_local (F : Test) (n : ℕ) : LocalOn (window 0 n) (localize F n) := by
  intro y z h
  apply congrArg F
  funext i
  change truncate n y i = truncate n z i
  unfold truncate
  split
  next hi => exact h i (by simpa using hi)
  rfl

theorem integral_localize (F : Test) (μ : Measure Profile) [IsProbabilityMeasure μ] :
    Tendsto (fun n => ∫ y, localize F n y ∂μ) atTop (𝓝 (∫ y, F y ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    (fun n => (localize F n).continuous.aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun y => F.norm_coe_le_norm (truncate n y))
  filter_upwards with y
  have hw : Tendsto (fun n => truncate n y) atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i.natAbs] with n hn
    exact (ite_eq_left hn).symm
  exact (F.continuous.tendsto y).comp hw

theorem Limit.stationary (h : Limit π φ) (t : ℝ≥0) :
    MeasurePreserving (fun p : Profile × Slice => advance p.1 p.2)
      ((π : Measure Profile).prod (clocks t)) (π : Measure Profile) := by
  let μ := (π : Measure Profile).prod (clocks t)
  let ν := μ.map (fun p => advance p.1 p.2)
  have hp : IsProbabilityMeasure ν :=
    ⟨by unfold ν; rw [Measure.map_apply measurable_advance MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩
  refine ⟨measurable_advance,?_⟩
  change ν = _
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  refine tendsto_nhds_unique (integral_localize F ν)
    ((integral_localize F (π : Measure Profile)).congr ?_)
  intro n
  unfold ν
  rw [integral_map measurable_advance.aemeasurable (localize F n).continuous.aestronglyMeasurable]
  exact (h.local_test (localize_local F n) t).symm

end
end KPZ.Equilibrium
