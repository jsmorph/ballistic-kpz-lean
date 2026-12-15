module

public import KPZ.Modulus.Envelope

@[expose] public section

namespace KPZ.Modulus

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set

variable {F : Passage} {ν : FieldLaw} {τ σ : Time}
  {a b c d e f g p q r s t u v x x' y y' z α β ε η : ℝ}
  {A B C D H K L M N Q R T U X Y Z : ℝ} {i j n m : ℕ}

theorem eighth (ht : 0 < t) (hd : |d| ≤ N)
    (hc : Y+Z = X)
    (hx : |X + d^2/t| ≤ d^2/t/100 + N^2/t/100)
    (hy : |Y + e^2/(t/8)| ≤ e^2/(t/8)/100 + N^2/t/100)
    (hz : |Z + (d-e)^2/(7*t/8)| ≤ (d-e)^2/(7*t/8)/100 + N^2/t/100) :
    |e| ≤ N/4 := by
  have hN := (abs_nonneg _).trans hd
  have hd' := sq_le_sq.mpr (hd.trans (le_abs_self _))
  have h₁ := (abs_le.mp hx).1
  have h₂ := (abs_le.mp hy).2
  have h₃ := (abs_le.mp hz).2
  field_simp at h₁ h₂ h₃
  have he : (8*e-d)^2 ≤ N^2 := by
    linarith only [hd',h₁,h₂,h₃,congrArg (t*·) hc,sq_nonneg N]
  have hh := sq_le_sq.mp he
  rw [abs_of_nonneg hN] at hh
  rw [abs_le] at hh hd ⊢
  constructor <;> linarith only [hd,hh]

theorem last_piece (ht : 0 < t) (hd : |d| ≤ 2*N)
    (hx : |X + d^2/t| ≤ d^2/t/100 + N^2/t/100) :
    |X| ≤ 5*(N^2/t) := by
  have hd' := sq_le_sq.mpr (hd.trans (le_abs_self _))
  rw [abs_le] at hx ⊢
  field_simp at hx ⊢
  constructor <;> linarith only [hx,hd',sq_nonneg d,sq_nonneg N]

theorem amplitude (hw : canonicalWidth τ ≤ 4*d) (hd : 0 < d) (R : ℝ) :
    (R*canonicalWidth τ)^2/τ.val ≤ R^2*(2*√d) := by
  have ht : 0 < τ.val := τ.property
  have he : canonicalHeight τ ≤ 2*√d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← canonicalWidth_sq,mul_pow,sq_sqrt hd.le]
    norm_num
    exact hw
  rw [mul_pow,← scales,← mul_assoc,mul_div_cancel_right₀ _ ht.ne']
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

namespace Budget

variable (h : Budget C p M u d Q)
include h

theorem terminal (hs : Shape C p u F s τ) (hw : canonicalWidth τ ≤ 4*d)
    (hd : d ≤ Q*canonicalWidth τ) (hx : |x| ≤ M) (hx' : |x-x'| ≤ d)
    (hy : |y-x| ≤ Q^p*canonicalWidth τ) :
    observe F s τ x y - observe F s τ x' y ≤ 20*√d*(Q^p)^2 := by
  have ht : 0 < τ.val := τ.property
  have hb := canonicalWidth_pos τ
  have hq := h.pos
  have hv : |y| ≤ M+Q^p*canonicalWidth τ := by
    linarith only [hx,hy,abs_sub_abs_le_abs_sub y x]
  have hτ : canonicalWidth τ ≤ 4*canonicalWidth τ := by linarith
  have hy' : |y-x'| ≤ 2*(Q^p*canonicalWidth τ) := by
    linarith only [hy,hx',abs_sub_le y x x',hd,mul_le_mul_of_nonneg_right h.high hb.le]
  have h₁ := last_piece ht (hy.trans (by linarith only [(abs_nonneg _).trans hy]))
    (h.estimate hs hd le_rfl hτ (Or.inr rfl) hv (x := x))
  have h₂ := last_piece ht hy' (h.estimate hs hd le_rfl hτ (Or.inr rfl) hv (x := x'))
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,amplitude hw h.distance (Q^p)]

theorem contraction (hs : Shape C p u F s τ)
    (hl : Shape C p u F s (left τ)) (hr : Shape C p u F (s+(left τ).val) (right τ))
    (hd : d ≤ Q*canonicalWidth (left τ)) (hx : |x| ≤ M)
    (hy : |y-x| ≤ Q^p*canonicalWidth τ)
    (hz : observe F s (left τ) x z + observe F (s+(left τ).val) (right τ) z y =
      observe F s τ x y) : |z-x| ≤ Q^p*canonicalWidth (left τ) := by
  have ht : 0 < τ.val := τ.property
  have hb := canonicalWidth_pos τ
  have hq := h.pos
  have hv : |y| ≤ M+Q^p*canonicalWidth τ := by
    linarith only [hx,hy,abs_sub_abs_le_abs_sub y x]
  have hx' : |x| ≤ M+Q^p*canonicalWidth τ := hx.trans (le_add_of_nonneg_right (by positivity))
  have hh := width_right τ
  rw [width_left] at hd ⊢
  have h₁ := h.estimate hs (hd.trans (mul_le_mul_of_nonneg_left (by linarith) hq.le))
    le_rfl (by linarith) (Or.inl rfl) hx' (y := y)
  have h₂ := h.estimate hl (by rw [width_left]; exact hd)
    (by rw [left_val]; linarith) (by rw [width_left]; linarith) (Or.inl rfl) hx' (y := z)
  have h₃ := h.estimate hr (hd.trans (mul_le_mul_of_nonneg_left hh hq.le))
    (by rw [right_val]; linarith) (by linarith) (Or.inr rfl) hv (x := z)
  rw [← mul_div_assoc]
  apply eighth ht hy hz h₁ h₂
  rw [sub_sub_sub_cancel_right]
  exact h₃

end Budget

end
end KPZ.Modulus
