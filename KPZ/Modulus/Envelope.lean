module

public import KPZ.Modulus.Basic

@[expose] public section

namespace KPZ.Modulus

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set

variable {F : Passage} {ν : FieldLaw} {τ σ : Time}
  {a b c d e f g p q r s t u v x x' y y' z α β ε η : ℝ}
  {A B C D H K L M N Q R T U X Y Z : ℝ} {i j n m : ℕ}

structure Budget (C p M u d Q : ℝ) : Prop where
  size : 1 ≤ Q
  factor : 1 ≤ C
  power : 1 ≤ p
  tail : 1 ≤ u
  distance : 0 < d
  small : d ≤ 1
  log : Real.log (1/d) ≤ Q
  window : M ≤ Q
  parameter : u ≤ Q
  threshold : 100*C*(p+16)^p ≤ Q

namespace Budget

variable (h : Budget C p M u d Q)
include h

theorem pos : 0 < Q := zero_lt_one.trans_le h.size

theorem high : Q ≤ Q^p := by simpa only [rpow_one] using
  rpow_le_rpow_of_exponent_le h.size h.power

theorem log_bound (hw : 0 < b) (hd : d ≤ Q*b)
    (hv : |v| ≤ M+4*Q^p*b) :
    u+Real.log (2+|v|/b) ≤ (p+16)*Q := by
  have hq := h.pos
  have hd' := h.distance
  have hr := h.size.trans h.high
  have hx : |v|/b ≤ Q^2/d + 4*Q^p := by
    rw [div_le_iff₀ hw,add_mul]
    refine hv.trans (add_le_add (h.window.trans ?_) le_rfl)
    rw [div_mul_eq_mul_div,le_div_iff₀ hd']
    nlinarith only [mul_le_mul_of_nonneg_left hd hq.le]
  have hg : 1 ≤ 1/d := (one_le_div hd').mpr h.small
  have hb : 1 ≤ Q^2 := one_le_pow₀ h.size
  have ht : 2+|v|/b ≤ 7*Q^2*Q^p*(1/d) := by
    have h₁ := le_mul_of_one_le_right (show 0 ≤ Q^2*(1/d) by positivity) hr
    have h₂ := le_mul_of_one_le_left (show 0 ≤ Q^p by positivity) (one_le_mul_of_one_le_of_one_le hb hg)
    have h₃ := one_le_mul_of_one_le_of_one_le hb hg
    rw [div_eq_mul_one_div _ d] at hx
    linarith only [hx,h₁,h₂,h₃]
  have hl := log_le_log (by positivity) ht
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_rpow hq] at hl
  push_cast at hl
  have hp := zero_le_one.trans h.power
  have hs := log_le_sub_one_of_pos hq
  linarith only [h.parameter,h.size,h.log,hl,hs,mul_le_mul_of_nonneg_left hs hp,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7),hp]

theorem error (hw : 0 < b) (hd : d ≤ Q*b)
    (hv : |v| ≤ M+4*Q^p*b) :
    C*(u+Real.log (2+|v|/b))^p ≤ (Q^p)^2/100 := by
  have hp := zero_le_one.trans h.power
  have hq := h.pos
  have hc := zero_le_one.trans h.factor
  have hu : 0 ≤ u+Real.log (2+|v|/b) := add_nonneg (zero_le_one.trans h.tail)
    (log_nonneg (by linarith [show 0 ≤ |v|/b by positivity]))
  have hb := mul_le_mul_of_nonneg_left
    (rpow_le_rpow hu (h.log_bound hw hd hv) hp) hc
  rw [mul_rpow (by positivity) hq.le] at hb
  linarith only [hb,mul_le_mul_of_nonneg_right (h.threshold.trans h.high)
    (show 0 ≤ Q^p by positivity)]

theorem estimate (hs : Shape C p u F s σ) (hd : d ≤ Q*canonicalWidth σ)
    (hσ : σ.val ≤ τ.val) (hτ : canonicalWidth τ ≤ 4*canonicalWidth σ)
    (hxy : v = x ∨ v = y) (hv : |v| ≤ M+Q^p*canonicalWidth τ) :
    |observe F s σ x y + (y-x)^2/σ.val| ≤
      (y-x)^2/σ.val/100 + (Q^p*canonicalWidth τ)^2/τ.val/100 := by
  apply le_trans (hs _ _ _ hxy)
  apply add_le_add le_rfl
  have hq := h.pos
  have hv' : |v| ≤ M+4*Q^p*canonicalWidth σ := by
    linarith only [hv,mul_le_mul_of_nonneg_left hτ (show 0 ≤ Q^p by positivity)]
  have h₁ := h.error (canonicalWidth_pos _) hd hv'
  apply le_trans (mul_le_mul h₁ (height_mono hσ) (canonicalHeight_pos _).le (by positivity))
  rw [mul_pow,← scales]
  have ht : 0 < τ.val := τ.property
  exact le_of_eq (by field_simp)

end Budget

end
end KPZ.Modulus
