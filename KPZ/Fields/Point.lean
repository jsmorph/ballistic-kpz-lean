module

public import KPZ.Fields.Planar
public import KPZ.Calibration.LocalKernel
public import KPZ.ScoreIntegrability

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Real

variable {t : ℝ≥0} {q : ℝ} {i j : ℤ} {k : ℕ} {ω : Slice}

def score0 (x y : ℤ) (ω : Slice) : ℝ := ↑((passageScore x y ω).unbotD 0)

/-- Section 17, the cost with an inaccessible score replaced by zero. -/
def Q0 (t : ℝ≥0) (x y : ℤ) (ω : Slice) : ℝ := speed*t - score0 x y ω

def B (t : ℝ≥0) (x : ℤ) : ℝ := ∫ ω, Q0 t 0 x ω ∂clocks t

@[fun_prop] theorem measurable_score0 (i j : ℤ) : Measurable (score0 i j) :=
  measurable_score i j

@[fun_prop] theorem measurable_Q0 (t : ℝ≥0) (i j : ℤ) : Measurable (Q0 t i j) :=
  measurable_const.sub (measurable_score0 i j)

theorem score0_integrable (t : ℝ≥0) (i j : ℤ) : Integrable (score0 i j) (clocks t) :=
  score_integrable t i j

theorem Q0_integrable (t : ℝ≥0) (i j : ℤ) : Integrable (Q0 t i j) (clocks t) :=
  (integrable_const _).sub (score0_integrable _ _ _)

theorem score0_eq (h : passageScore i j ω = ↑k) : score0 i j ω = k := by
  simp [score0,h]

theorem score0_nonneg (i j : ℤ) (ω : Slice) : 0 ≤ score0 i j ω := Nat.cast_nonneg _

theorem score0_le_seed (hd : FiniteDepth ω i) (j : ℤ) : score0 i j ω ≤ seed i ω := by
  cases h : passageScore i j ω using WithBot.recBotCoe with
  | bot => simp [score0,h]
  | coe k => rw [score0_eq h]; exact Nat.cast_le.mpr ((passageScore_eq.mp h).le_seed hd)

theorem score_shift (i j a : ℤ) (ω : Slice) :
    passageScore i j (relabel (Equiv.addRight a) ω) = passageScore (i+a) (j+a) ω := by
  cases h : passageScore (i+a) (j+a) ω using WithBot.recBotCoe with
  | coe k => exact (passageScore_shift _ _ _ _ _).mpr h
  | bot =>
    by_contra he
    obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp he
    exact WithBot.coe_ne_bot (((passageScore_shift _ _ _ _ _).mp hk.symm).symm.trans h)

theorem score0_mean (t : ℝ≥0) (i j : ℤ) :
    (∫ ω, score0 i j ω ∂clocks t) = speed*t - B t (j-i) := by
  have he := integral_preserving (relabel_clocks (Equiv.addRight i) t)
    (measurable_score0 0 (j-i))
  have hs (ω : Slice) : score0 0 (j-i) (relabel (Equiv.addRight i) ω) = score0 i j ω := by
    simp [score0,score_shift]
  simp_rw [hs] at he
  rw [he,B,show Q0 t 0 (j-i) = fun ω => speed*t - score0 0 (j-i) ω from rfl,
    integral_sub (integrable_const _) (score0_integrable _ _ _),integral_const,
    probReal_univ,one_smul,sub_sub_cancel]

theorem Q0_mean (t : ℝ≥0) (i j : ℤ) : (∫ ω, Q0 t i j ω ∂clocks t) = B t (j-i) := by
  unfold Q0
  rw [integral_sub (integrable_const _) (score0_integrable _ _ _),integral_const,
    probReal_univ,one_smul,score0_mean,sub_sub_cancel]

theorem B_nonneg (t : ℝ≥0) (j : ℤ) : 0 ≤ B t j := by
  have h : (∫ ω, score0 0 j ω ∂clocks t) ≤ ∫ ω, (seed 0 ω : ℝ) ∂clocks t := by
    apply integral_mono_ae (score0_integrable _ _ _) (seed_integrable _ _)
    filter_upwards [finite_depth t] with ω hw
    exact score0_le_seed (hw _) _
  rw [score0_mean,sub_zero,mean_seed] at h
  linarith [mean_le_speed t]

theorem B_upper (t : ℝ≥0) (j : ℤ) : B t j ≤ speed*t := by
  have h : 0 ≤ ∫ ω, score0 0 j ω ∂clocks t := integral_nonneg (fun _ => score0_nonneg _ _ _)
  rw [score0_mean,sub_zero] at h
  exact sub_nonneg.mp h

def reachRate (q : ℝ) : ℝ := (1-q)^2/4

theorem reachRate_pos (h : q < 1) : 0 < reachRate q := by
  unfold reachRate
  have := sub_pos.mpr h
  positivity

theorem inaccessible_le (ht : 0 < t) (hq : q < 1) (hx : |(j : ℝ)-i| ≤ q*t) :
    (clocks t).real {ω | passageScore i j ω = ⊥} ≤ exp (-(reachRate q)*t) := by
  have hp := NNReal.coe_pos.mpr ht
  have hu := mul_pos (sub_pos.mpr hq) hp
  have hμ : mu (j-i) 0 + (1-q)*t ≤ t := by
    rw [mu_horizontal,cast_abs_int,Int.cast_sub]
    linarith
  have hl := point_late t _ _ hu hμ
  rw [show -(((1-q)*(t : ℝ))^2) / (4*t) = -(reachRate q)*t by
    unfold reachRate; field_simp] at hl
  have hshift := (relabel_clocks (Equiv.addRight i) t).measureReal_preimage
    (measurable_unreachable 0 (j-i)).nullMeasurableSet
  have hs : (relabel (Equiv.addRight i)) ⁻¹' {ω | passageScore 0 (j-i) ω = ⊥} =
      {ω | passageScore i j ω = ⊥} := by
    ext ω
    simp [score_shift]
  rw [hs] at hshift
  rw [hshift]
  apply le_trans _ hl
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [finite_depth t] with ω hd
  intro h0 h
  have hs' := (point_score (hd 0)).mp h
  rw [show passageScore 0 (j-i) ω = ⊥ from h0] at hs'
  exact WithBot.not_coe_le_bot _ hs'

end
end KPZ.Fields
