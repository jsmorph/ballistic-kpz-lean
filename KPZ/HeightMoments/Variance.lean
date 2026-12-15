module

public import KPZ.HeightMoments.Saving

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields ProbabilityTheory Real

def free (ω : Slice) : ℝ := seed 0 ω

def vertical : Slice → ℝ := score0 0 0

structure ScoreRange (X : Slice → ℝ) : Prop where
  measurable : Measurable X
  range : ∀ t : ℝ≥0, ∀ᵐ ω ∂clocks t, vertical ω ≤ X ω ∧ X ω ≤ free ω

theorem free_range : ScoreRange free := by
  refine ⟨by unfold free;fun_prop,fun t => ?_⟩
  filter_upwards [finite_depth t] with ω h using ⟨score0_le_seed (h _) _,le_rfl⟩

theorem vertical_range : ScoreRange vertical := by
  refine ⟨measurable_score0 _ _,fun t => ?_⟩
  filter_upwards [finite_depth t] with ω h using ⟨le_rfl,score0_le_seed (h _) _⟩

variable {X : Slice → ℝ}

theorem ScoreRange.square (h : ScoreRange X) (t : ℝ≥0) : MemLp X 2 (clocks t) := by
  apply (memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable).mpr
  refine (seed_pow_integrable t 0 2).mono' (h.measurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [h.range t] with ω hr
  rw [norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ ((score0_nonneg _ _ _).trans hr.1) hr.2 2

theorem ScoreRange.integrable (h : ScoreRange X) (t : ℝ≥0) : Integrable X (clocks t) :=
  (h.square t).integrable (by norm_num)

theorem ScoreRange.mean_bound (h : ScoreRange X) (t : ℝ≥0) :
    (∫ ω, X ω ∂clocks t) ≤ speed*t := by
  refine le_trans ?_ (mean_le_speed t)
  exact integral_mono_ae (h.integrable t) (seed_integrable t 0)
    ((h.range t).mono fun _ hr => hr.2)

theorem ScoreRange.variance (h : ScoreRange X) (t : ℝ≥0) :
    (clocks t).real {ω | speed*t+1*beta t ≤ score0 0 0 ω} * beta t^2 ≤
      ProbabilityTheory.variance X (clocks t) := by
  let m := ∫ ω, X ω ∂clocks t
  have hm : m ≤ speed*t := h.mean_bound t
  have hi : Integrable (fun ω => (X ω-m)^2) (clocks t) :=
    ((h.square t).sub (memLp_const m)).integrable_sq
  rw [variance_eq_integral h.measurable.aemeasurable,mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) hi (beta t ^ 2))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply PressureBlocks.real_mono_ae
  filter_upwards [h.range t] with ω hr he
  apply pow_le_pow_left₀ (beta_pos t).le _ 2
  have h₁ : speed*t+1*beta t ≤ X ω := le_trans he hr.1
  linarith

theorem variance_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ X : Slice → ℝ, ScoreRange X →
      c * beta t^2 ≤ variance X (clocks t) := by
  obtain ⟨c,hc,h⟩ := saving zero_lt_one
  exact ⟨c,hc,fun t ht _ hX =>
    (mul_le_mul_of_nonneg_right (h t ht) (sq_nonneg _)).trans (hX.variance t)⟩

end
end KPZ.HeightMoments
