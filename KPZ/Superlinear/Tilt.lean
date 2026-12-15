module

public import KPZ.Superlinear.Jump

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

variable {t : ℝ≥0} {a M : ℝ}

def failure (t : ℝ≥0) (p a : ℝ) : Set Slice :=
  {ω | tilted (slope p) 0 ω < speed*t + a/2}

theorem measurable_failure (t : ℝ≥0) (p a : ℝ) : MeasurableSet (failure t p a) :=
  measurableSet_lt (measurable_tilted _ _) measurable_const

theorem score_zero {ω : Slice} (h : FiniteDepth ω 0) (p : ℝ) :
    score0 0 0 ω ≤ tilted p 0 ω := by
  cases hs : passageScore 0 0 ω using WithBot.recBotCoe with
  | bot => simpa [score0,hs] using h.tilted_nonneg p
  | coe k => rw [score0_eq hs]; simpa using tilt_from_point p h hs

theorem mean_deficit (ha : 0 < a) (hM : 0 < M) (p : ℝ) (t : ℝ≥0) :
    (speed*t+a/2-tiltMean (slope p) t)*(M*a) ≤
      (clocks t).real (failure t p a) * ((M*a)^2+a/2*(M*a)) +
        ∫ ω, positive t ω ^ 2 ∂clocks t := by
  let E := failure t p a
  let b := (M*a)^2+a/2*(M*a)
  have he := measurable_failure t p a
  have hi := (integrable_const b (μ := clocks t)).indicator he
  have hj := (integrable_const (speed*t+a/2) (μ := clocks t)).sub (tilted_integrable (slope p) 0 t)
  have h : (∫ ω, (speed*t+a/2-tilted (slope p) 0 ω)*(M*a) ∂clocks t) ≤
      ∫ ω, E.indicator (fun _ => b) ω + positive t ω ^ 2 ∂clocks t := by
    apply integral_mono_ae (hj.mul_const _) (hi.add (positive_square _))
    filter_upwards [finite_depth t] with ω hd
    change (speed*t+a/2-tilted (slope p) 0 ω)*(M*a) ≤
      E.indicator (fun _ => b) ω + positive t ω ^ 2
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_mem hw]
      have hu : speed*t-tilted (slope p) 0 ω ≤ positive t ω :=
        (sub_le_sub_left (score_zero (hd _) _) _).trans (le_max_left _ _)
      unfold b
      nlinarith only [mul_le_mul_of_nonneg_right hu (mul_pos hM ha).le,
        sq_nonneg (positive t ω-M*a),sq_nonneg (positive t ω),sq_nonneg (M*a)]
    rw [Set.indicator_of_notMem hw,zero_add]
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hw))
      (mul_pos hM ha).le).trans (sq_nonneg _)
  rw [integral_mul_const,integral_sub (integrable_const _) (tilted_integrable _ _ _),
    integral_const,probReal_univ,one_smul,integral_add hi (positive_square _),
    integral_indicator_const _ he,smul_eq_mul] at h
  exact h

theorem failure_floor (hK : 0 < K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a p : ℝ) (t : ℝ≥0), 0 < a → 0 < p → p*t ≤ a/4 →
      (∫ ω, positive t ω ^ 2 ∂clocks t) ≤ (K*a)^2 →
      ε ≤ (clocks t).real (failure t p a) := by
  let M := 8*K^2
  have hM : 0 < M := by unfold M; positivity
  refine ⟨K^2/(M^2+M/2),by positivity,?_⟩
  intro a p t ha hp ht hi
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < a^2)
  have h₀ : a/4 ≤ speed*t+a/2-tiltMean (slope p) t := by
    have hh := (tiltMean_le _ t).trans (mul_le_mul_of_nonneg_right (slope_tilt hp) t.coe_nonneg)
    linarith only [ht,hh]
  have h := (mul_le_mul_of_nonneg_right h₀ (mul_pos hM ha).le).trans
    ((mean_deficit ha hM p t).trans (add_le_add le_rfl hi))
  unfold M at *
  linarith only [h]

end
end KPZ.Superlinear
