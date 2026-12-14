module

public import KPZ.Fields.SpatialTail

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

variable {D q E R u : ℝ} {t : ℝ≥0}

/-- Only reachable pairs enter the optimizing identity, so a truncated cost
suffices even at tail parameters above the cone cutoff. -/
def Column (t : ℝ≥0) (R E : ℝ) (ω : Slice) : Prop :=
  ∀ y : ℤ, |(y:ℝ)| ≤ R → |Q0 t 0 y ω| ≤ E

theorem column_measurable (t : ℝ≥0) (R E : ℝ) :
    MeasurableSet {ω | Column t R E ω} := by
  simp only [Column,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_Q0 _ _ _)) measurable_const

theorem column_coarse (ht : 0 < t) (h₁ : speed*t ≤ E) (h₂ : beta t*u ≤ E) (R : ℝ) :
    (clocks t).real {ω | ¬Column t R E ω} ≤ exp 1 * exp (-u) := by
  have hb := beta_pos t
  have hh := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le)
    (seed_centered_integrable (one_div_pos.mpr hb).le t) (exp u)
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ (hh.trans (seed_cost_mgf ht))
  apply mul_le_mul_of_nonneg_left _ (exp_pos u).le
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [finite_depth t] with ω hd hω
  by_contra he
  have hh := lt_of_not_ge (show ¬exp u ≤ exp (1/beta t * ((seed 0 ω:ℝ) - speed*t)) from he)
  rw [exp_lt_exp,one_div,inv_mul_lt_iff₀ hb] at hh
  apply hω
  intro y _
  rw [abs_le,Q0]
  constructor <;> linarith only [hh,h₁,h₂,score0_le_seed (hd 0) y,score0_nonneg 0 y ω]

theorem column_bounds (ha : AngularContraction) (hc : CenteredTail) (hg : BetaGrowth)
    (hD : 1 ≤ D) (hq : 0 ≤ q) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ u : ℝ, 1 ≤ u →
      (clocks t).real {ω | ¬Column t (D*u^q*spatialWidth t) (C*beta t*u^p) ω} ≤
        C*exp (-u) := by
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := window_bounds ha hc hg hD hq
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  let B := max C (max (exp 1) (speed * ((T:ℝ)+1)))
  let P := max p (max 1 (1/δ))
  have hB : C ≤ B := le_max_left _ _
  have hP : p ≤ P := le_max_left _ _
  have hB' : exp 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hP' : 1 ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨B,P,hC.trans_le hB,hp.trans_le hP,?_⟩
  intro t ht u hu
  have ht₀ := zero_lt_one.trans_le ht
  have hp₀ := NNReal.coe_pos.mpr ht₀
  have hu₀ := zero_lt_one.trans_le hu
  have hv := speed_pos
  have hb := beta_pos t
  by_cases hr : T ≤ t ∧ u ≤ (t:ℝ)^δ
  · apply le_trans _ ((hT t hr.1 _ hu hr.2).trans (mul_le_mul_of_nonneg_right
      hB (exp_pos _).le))
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hn hw
    apply hn
    intro y hy
    have hd := zero_lt_one.trans_le hD
    have hh : 0 ≤ D*u^q*spatialWidth t := mul_nonneg (by positivity) (spatialWidth_pos ht₀).le
    exact (hw 0 y (by simpa) hy).2.trans (larger_error _ hC hB hP hu)
  apply le_trans _ (mul_le_mul_of_nonneg_right hB' (exp_pos _).le)
  apply column_coarse ht₀
  · have hh := large_parameter hδ (show 1/δ ≤ P from
      (le_max_right _ _).trans (le_max_right _ _)) hu hr
    have he : speed * ((T : ℝ)+1) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    apply (mul_le_mul_of_nonneg_left hh hv.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he.trans
      (le_mul_of_one_le_right (hC.le.trans hB) (beta_one_le t))) (by positivity)
  · have hh : 1 ≤ B := (one_le_exp_iff.mpr zero_le_one).trans hB'
    exact larger_error t zero_lt_one hh hP' hu |>.trans' (by simp)

end
end KPZ.Fields
