module

public import KPZ.PointScore

@[expose] public section

namespace KPZ

open MeasureTheory Filter Real Topology
open scoped NNReal ENNReal
noncomputable section

def Accurate (x : ℤ) (t C : ℝ) (ω : Slice) :=
  ∃ k : ℕ, passageScore 0 x ω = ↑k ∧ |(k : ℝ) - scoreShape x t| ≤ C * shapeError t

theorem measurable_accurate (x : ℤ) (t C : ℝ) : MeasurableSet {ω | Accurate x t C ω} := by
  unfold Accurate
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k =>
    (passageScore_measurable 0 x k).inter (measurableSet_setOfPred.mpr measurable_const)

theorem Accurate.mono {x : ℤ} {t C D : ℝ} {ω : Slice} (h : Accurate x t C ω) (hl : C ≤ D) :
    Accurate x t D ω := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk,he.trans (mul_le_mul_of_nonneg_right hl (sqrt_nonneg _))⟩

theorem between_scores {x : ℤ} {t C : ℝ} (ht : 1 ≤ t) {ω : Slice} (hd : FiniteDepth ω 0)
    (hl : (point x ⌊scoreShape x t - C * shapeError t⌋₊).arrived ω)
    (hu : ¬(point x ⌈scoreShape x t + C * shapeError t⌉₊).arrived ω) :
    Accurate x t (C+2) ω := by
  rw [point_score hd] at hl hu
  cases hk : passageScore 0 x ω using WithBot.recBotCoe with
  | bot => rw [hk] at hl; exact (WithBot.not_coe_le_bot _ hl).elim
  | coe k =>
    rw [hk] at hl hu
    have h₁ : ⌊scoreShape x t - C * shapeError t⌋₊ ≤ k := WithBot.coe_le_coe.mp hl
    have h₂ : k < ⌈scoreShape x t + C * shapeError t⌉₊ :=
      lt_of_not_ge fun he => hu (WithBot.coe_le_coe.mpr he)
    have h₃ := Nat.lt_ceil.mp h₂
    have h₄ := Nat.lt_floor_add_one (scoreShape x t - C * shapeError t)
    have h₅ := Nat.cast_le (α := ℝ) |>.mpr h₁
    refine ⟨k,hk,abs_le.mpr ?_⟩
    constructor <;> linarith [shapeError_one_le ht]

theorem interior_deviation {q A B : ℝ} (hq : q < 1) (hA : 0 < A)
    (hB : 0 ≤ B) (hBA : B ≤ (A+1)^2) {t : ℝ≥0} (ht : 2 ≤ (t : ℝ))
    (ht₁ : timeFactor A * shapeError t ≤ t)
    (ht₂ : scoreFactor q A * shapeError t ≤ (1-q)*t)
    {x : ℤ} (hx : |(x : ℝ)| ≤ q*t) :
    (clocks t).real {ω | ¬Accurate x t (scoreFactor q A + 2) ω} ≤ 2*(t : ℝ)^(-B) := by
  let d := scoreFactor q A * shapeError t
  let u := timeFactor A * shapeError t
  let b := scoreShape x t
  let k := ⌊b-d⌋₊
  let l := ⌈b+d⌉₊
  have hp : 0 < (t : ℝ) := by linarith
  have he := shapeError_pos (show 1 ≤ (t : ℝ) by linarith)
  have hu : 0 < u := mul_pos (timeFactor_pos hA) he
  have hd : 0 < d := mul_pos (scoreFactor_pos hq hA) he
  have hm : |(x : ℝ)| ≤ t := hx.trans (mul_lt_of_lt_one_left hp hq).le
  have hb : d ≤ b := le_trans (by unfold d; linarith) (scoreShape_spec hp hm).1
  have hk : (k : ℝ) ≤ b-d := Nat.floor_le (sub_nonneg.mpr hb)
  have hl : b+d ≤ (l : ℝ) := Nat.le_ceil _
  have hs : speed * ((timeFactor A + 66560) * shapeError t) = (1-q) * d :=
    score_margin hq A _
  have hlow : mu x k + u ≤ t := by
    have hlk := chord_left hp hq hx (Nat.cast_nonneg k)
      (show 0 ≤ (timeFactor A + 66560) * shapeError t from
        mul_nonneg (by linarith [timeFactor_pos hA]) he.le)
      (hs.le.trans (mul_le_mul_of_nonneg_left (by change d ≤ b - (k : ℝ); linarith)
        (sub_nonneg.mpr hq.le)))
    have h₁ := score_mean_error ht hm (show (k : ℝ) ≤ b by linarith)
    unfold u
    linarith
  have hhigh : (t : ℝ) + u ≤ mu x l := by
    refine (chord_right hp hq hx hu.le ?_).trans (shape_le_mu x l)
    apply le_trans _ (mul_le_mul_of_nonneg_left (show d ≤ (l : ℝ)-b by linarith)
      (sub_nonneg.mpr hq.le))
    rw [← hs]
    exact mul_le_mul_of_nonneg_left (by unfold u; linarith) speed_pos.le
  have h₁ := (point_late t x k hu hlow).trans
    (deviation_error ht hB hBA ht₁ (by positivity) (by change 4*(t : ℝ) ≤ 4*(t+2*u); linarith))
  have h₂ := (point_early t x l hu hhigh).trans
    (deviation_error ht hB hBA ht₁ (by positivity) le_rfl)
  rw [two_mul]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [finite_depth t] with ω hω
  intro hn
  by_cases h : (point x k).arrived ω
  · exact Or.inr (by_contra fun z => hn (between_scores (by linarith) (hω 0) h z))
  exact Or.inl h

theorem interior_point {q A : ℝ} (hq : q < 1) (hA : 0 < A) {t : ℝ≥0} (ht : 2 ≤ (t : ℝ))
    (ht₁ : timeFactor A * shapeError t ≤ t)
    (ht₂ : scoreFactor q A * shapeError t ≤ (1-q)*t)
    {x : ℤ} (hx : |(x : ℝ)| ≤ q*t) :
    (clocks t).real {ω | ¬Accurate x t (scoreFactor q A + 2) ω} ≤ 2*(t : ℝ)^(-(A+1)) :=
  interior_deviation hq hA (by positivity) (by nlinarith) ht ht₁ ht₂ hx

end
end KPZ
