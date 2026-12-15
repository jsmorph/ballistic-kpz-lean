module

public import KPZ.EnvelopeMarks.Tail
public import KPZ.EnvelopeBoxes.Theorem

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

open Fields.Contact
variable {α η ρ : ℝ}

/-- Choice of exponents in Lemma 18.9. -/
structure Rates (α ξ : ℝ) : Prop where
  positive : 0 < α
  half : α < 1/2
  lower : (1/2-α)/(1-α) < ξ
  upper : ξ < 1/2

theorem Rates.pos (h : Rates α ξ) : 0 < ξ :=
  (div_pos (by linarith [h.half]) (by linarith [h.half])).trans h.lower

theorem Rates.gap (h : Rates α ξ) : 1/2 < α + (1-α)*ξ := by
  linarith [(div_lt_iff₀ (by linarith [h.half] : 0 < 1-α)).mp h.lower]

theorem Rates.gap_lt (h : Rates α ξ) : α + (1-α)*ξ < 1 := by
  nlinarith [h.half,h.upper]

theorem Rates.transfer (h : Rates α ξ) :
    ∃ η ρ : ℝ, 1/4 < η ∧ η < 1/2 ∧ ξ ≤ η ∧ 0 < ρ ∧ ρ+η ≤ 1 ∧
      (η = ξ ∨ (1-α)*(η-ξ) ≤ (α-1/3)*(1-ρ-η)) := by
  rcases lt_or_ge (1/4) ξ with hh|hh
  · exact ⟨ξ,1/4,hh,h.upper,le_rfl,by norm_num,by linarith [h.upper],Or.inl rfl⟩
  let ρ := (α+(1-α)*ξ-1/2)/4
  have hρ : 0 < ρ := div_pos (sub_pos.mpr h.gap) (by norm_num)
  have hu : ρ < 1/8 := by unfold ρ; linarith [h.gap_lt]
  refine ⟨1/4+ρ,ρ,by linarith,by linarith,by linarith,hρ,by linarith,Or.inr ?_⟩
  have he : 4*ρ = α+(1-α)*ξ-1/2 := by unfold ρ;ring
  nlinarith [h.half]

def ratio (α : ℝ) (t : ℝ≥0) := 2 * realScale α t / beta t

def relative (α : ℝ) (t : ℝ≥0) (x : ℤ) := 1+B t x / realScale α t

def weight (α ξ : ℝ) (t : ℝ≥0) (x : ℤ) := realScale α t * relative α t x ^ ξ

def charge (α : ℝ) (t : ℝ≥0) (x : ℤ) := log (2+B t x/realScale α t)

theorem ratio_eq (α : ℝ) (t : ℝ≥0) : ratio α t * beta t = 2 * realScale α t :=
  div_mul_cancel₀ _ (beta_pos t).ne'

theorem Rates.allowed (h : Rates α ξ) (ht : 1 ≤ t) :
    EnvelopeBoxes.Admissible t (realScale α t) :=
  EnvelopeBoxes.admissible h.positive.le (by linarith [h.half]) ht

theorem Rates.ratio_one (h : Rates α ξ) (ht : 1 ≤ t) : 1 ≤ ratio α t :=
  (one_le_div (beta_pos t)).mpr (h.allowed ht).lower

theorem relative_one (α : ℝ) (t : ℝ≥0) (x : ℤ) : 1 ≤ relative α t x :=
  le_add_of_nonneg_right (div_nonneg (B_nonneg _ _) (realScale_pos _ _).le)

theorem le_weight (hξ : 0 ≤ ξ) (α : ℝ) (t : ℝ≥0) (x : ℤ) :
    realScale α t ≤ weight α ξ t x :=
  le_mul_of_one_le_right (realScale_pos _ _).le (one_le_rpow (relative_one _ _ _) hξ)

theorem charge_nonneg (α : ℝ) (t : ℝ≥0) (x : ℤ) : 0 ≤ charge α t x := by
  apply log_nonneg
  linarith [div_nonneg (B_nonneg t x) (realScale_pos α t).le]

theorem Rates.relative_le (h : Rates α ξ) (ht : 1 ≤ t) (x : ℤ) :
    1+B t x/beta t ≤ ratio α t * relative α t x := by
  rw [relative,mul_add,mul_one,ratio,mul_div_assoc']
  have he : 2 * realScale α t / beta t * B t x / realScale α t =
      2*(B t x / beta t) := by
    have := realScale_pos α t
    have := beta_pos t
    field_simp
  have hh := h.ratio_one ht
  unfold ratio at hh
  linarith [div_nonneg (B_nonneg t x) (beta_pos t).le]

end
end KPZ.EnvelopeMarks
