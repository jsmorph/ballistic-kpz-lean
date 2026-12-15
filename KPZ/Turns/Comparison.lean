module

public import KPZ.Turns.Alternatives

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

variable {n h : ℕ} {a ε K C : ℝ} {R : Strip}

theorem Strip.Bound.maximal (H : R.Bound n a M ε K) (ha : 0 < a) (hM : 0 < M)
    (hh : M*a ≤ speed*h) (hn : M*a ≤ speed*n)
    (h₀ : (∫ ω, R.error false n h a M ω ∂experiment n h) ≤ 4*ε)
    (h₁ : (∫ ω, R.error true n h a M ω ∂experiment n h) ≤ 4*ε) :
    (∫ ω, max (R.alternative n a M false ω) (R.alternative n a M true ω)
      ∂experiment n h) ≤ 8*ε := by
  let μ := experiment n h
  let X := terminal n h a
  let Y := R.alternative n a M false
  let Z := R.alternative n a M true
  let U := R.error false n h a M
  let V := R.error true n h a M
  have hX : Integrable X μ := terminal_integrable _ _ _
  have hY : Integrable Y μ := H.alternative_integrable _ _
  have hZ : Integrable Z μ := H.alternative_integrable _ _
  have hU : Integrable U μ := H.error_integrable ha _ _
  have hV : Integrable V μ := H.error_integrable ha _ _
  have hYZ : Integrable (fun ω => max (Y ω) (Z ω)) μ := hY.sup hZ
  have hg : (∫ ω, X ω + max (Y ω) (Z ω) ∂μ) ≤ ∫ ω, U ω + V ω ∂μ := by
    apply integral_mono_ae (hX.add hYZ) (hU.add hV)
    filter_upwards [clean n h] with ω hc
    simp only [Pi.add_apply,← max_add_add_left]
    apply max_le
    · exact (R.error_le false ha hM hh hn hc).trans
        (le_add_of_nonneg_right (R.error_nn true ha hM _ _ _))
    exact (R.error_le true ha hM hh hn hc).trans
      (le_add_of_nonneg_left (R.error_nn false ha hM _ _ _))
  rw [integral_add hX hYZ,integral_add hU hV] at hg
  have hX' : 0 ≤ ∫ ω, X ω ∂μ := terminal_mean _ _ ha
  exact (le_add_of_nonneg_left hX').trans (hg.trans
    ((add_le_add h₀ h₁).trans (le_of_eq (by ring))))

theorem Strip.Bound.vertical_bound (H : R.Bound n a M ε K) (ha : 0 < a) (hM : 0 < M)
    (hε : 0 < ε) (hh : M*a ≤ speed*h) (hn : M*a ≤ speed*n)
    (hb : ∀ x y : ℤ, |y-x| ≤ 2*R.w → (∫ ξ, costGap h a x y ξ ∂clocks h) ≤ ε)
    (he : (∫ ξ, positive (total n h) ξ ^ 2 ∂clocks (total n h)) ≤ (C*a)^2)
    (hC : C^2+2*K ≤ ε*M) :
    (∫ ω, terminalPos n h a ω ∂experiment n h) ≤ 16*ε := by
  let μ := experiment n h
  let Y := R.alternative n a M false
  let U := R.error false n h a M
  have hY : Integrable Y μ := H.alternative_integrable _ _
  have hU : Integrable U μ := H.error_integrable ha _ _
  have hg : (∫ ω, terminalPos n h a ω ∂μ) ≤
      ∫ ω, (max (Y ω) 0 - Y ω) + U ω ∂μ := by
    apply integral_mono_ae (terminalPos_integrable _ _ _) ((hY.pos_part.sub hY).add hU)
    filter_upwards [clean n h] with ω hc
    have h₁ : terminal n h a ω + Y ω ≤ U ω := R.error_le false ha hM hh hn hc
    have h₂ : 0 ≤ U ω := R.error_nn false ha hM _ _ ω
    simp only [Pi.add_apply,Pi.sub_apply]
    rw [terminalPos,positive,div_le_iff₀ ha]
    apply max_le
    · rw [← div_le_iff₀ ha]
      change terminal n h a ω ≤ _
      linarith only [h₁,le_max_right (Y ω) 0]
    exact mul_nonneg (add_nonneg (sub_nonneg.mpr (le_max_left _ _)) h₂) ha.le
  have hi : Integrable (fun ω => max (Y ω) 0-Y ω) μ := hY.pos_part.sub hY
  rw [integral_add hi hU,integral_sub hY.pos_part hY] at hg
  have h₀ := H.error_mean ha hM false hb he hC
  have h₁ := H.error_mean ha hM true hb he hC
  have hmax := H.maximal ha hM hh hn h₀ h₁
  have hplus : (∫ ω, max (Y ω) 0 ∂μ) ≤ 8*ε+2*ε :=
    (H.comparison h hε).trans (add_le_add_left hmax _)
  have hmean : -(2*ε) ≤ ∫ ω, Y ω ∂μ := H.alternative_mean _ _
  have herr : (∫ ω, U ω ∂μ) ≤ 4*ε := h₀
  apply hg.trans
  linarith only [hplus,hmean,herr]

end
end KPZ.Turns
