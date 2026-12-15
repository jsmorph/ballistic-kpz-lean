module

public import KPZ.Turns.Gaps

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

variable {n h : ℕ} {a K : ℝ}

theorem terminal_integrable (n h : ℕ) (a : ℝ) :
    Integrable (terminal n h a) (experiment n h) :=
  ((assemble_law n h).integrable_comp_of_integrable (Q0_integrable _ 0 0)).div_const _

theorem terminal_mean (n h : ℕ) (ha : 0 < a) :
    0 ≤ ∫ ω, terminal n h a ω ∂experiment n h := by
  unfold terminal
  rw [integral_div,integral_preserving (assemble_law n h) (measurable_Q0 _ _ _),Q0_mean,sub_zero]
  exact div_nonneg (B_nonneg _ _) ha.le

theorem terminalPos_integrable (n h : ℕ) (a : ℝ) :
    Integrable (terminalPos n h a) (experiment n h) :=
  ((assemble_law n h).integrable_comp_of_integrable (positive_integrable _)).div_const _

theorem terminalPos_square (n h : ℕ) (a : ℝ) :
    Integrable (fun ω => terminalPos n h a ω ^ 2) (experiment n h) := by
  simp only [terminalPos,div_pow]
  exact ((assemble_law n h).integrable_comp_of_integrable (positive_square _)).div_const _

theorem terminalPos_mean (ha : 0 < a)
    (hp : q ≤ (clocks (total n h)).real (offer (total n h) 0 0 (-a))) :
    q ≤ ∫ ω, terminalPos n h a ω ∂experiment n h := by
  unfold terminalPos
  rw [integral_div,integral_preserving (assemble_law n h) (positive_measurable _),
    le_div_iff₀ ha]
  exact (mul_le_mul_of_nonneg_right hp ha.le).trans (expected_lower _ _)

theorem terminalPos_moment (ha : 0 < a)
    (he : (∫ ξ, positive (total n h) ξ ^ 2 ∂clocks (total n h)) ≤ (K*a)^2) :
    (∫ ω, terminalPos n h a ω ^ 2 ∂experiment n h) ≤ K^2 := by
  simp only [terminalPos,div_pow]
  rw [integral_div,integral_preserving (assemble_law n h)
    (show Measurable (fun ξ => positive (total n h) ξ ^ 2) by fun_prop),
    div_le_iff₀ (by positivity),← mul_pow]
  exact he

end
end KPZ.Turns
