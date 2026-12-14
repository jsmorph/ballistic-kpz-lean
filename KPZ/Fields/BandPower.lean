module

public import KPZ.Fields.PriceMesh

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Contact
open Separation Real

def bandExponent (κ : ℝ) := κ/(2+κ)

def bandFactor (κ K f c H : ℝ) :=
  exp ((2*(log c-log H) - log K + κ*log f) / (2+κ))

theorem bandExponent_pos {κ : ℝ} (hk : 0 < κ) : 0 < bandExponent κ :=
  div_pos hk (by positivity)

variable {κ K f c H A B W U V p q L : ℝ}

theorem power_bound (hk : 0 < κ) (hK : 0 < K) (hf : 0 < f) (hc : 0 < c)
    (hH : 0 < H) (hA : 0 < A) (hB : 0 < B) (hW : 0 < W) (hU : 0 < U)
    (hV : 0 < V) (hp : 0 < p) (hq : 0 < q) (hL : 0 < L)
    (h₁ : q*(A*L*f) ≤ p*B) (h₂ : U/V ≤ K*(q/p)^κ) (h₃ : V ≤ W)
    (h₄ : c*A*√(W/U) ≤ H*B) :
    bandFactor κ K f c H * L^(bandExponent κ) * A ≤ B := by
  have he₁ := log_le_log (by positivity) h₁
  rw [log_mul hq.ne' (by positivity),log_mul (by positivity) hf.ne',
    log_mul hA.ne' hL.ne',log_mul hp.ne' hB.ne'] at he₁
  have he₂ := log_le_log (by positivity) h₂
  rw [log_div hU.ne' hV.ne',log_mul hK.ne' (by positivity),log_rpow (by positivity),
    log_div hq.ne' hp.ne'] at he₂
  have he₃ := log_le_log hV h₃
  have he₄ := log_le_log (by positivity) h₄
  rw [log_mul (by positivity) (by positivity),log_mul hc.ne' hA.ne',log_sqrt (by positivity),
    log_div hW.ne' hU.ne',log_mul hH.ne' hB.ne'] at he₄
  unfold bandFactor bandExponent
  rw [← log_le_log_iff (by positivity) hB,log_mul (by positivity) hA.ne',
    log_mul (by positivity) (by positivity),log_exp,log_rpow hL,
    div_mul_eq_mul_div,← add_div,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he₁ hk.le,he₂,he₃,he₄]

theorem short_bound (hk : 0 < κ) (hf : 0 < f) (hA : 0 < A) (hp : 0 < p)
    (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x)
    (h₁ : q*(A*L*f) ≤ p*B) (h₂ : x*p ≤ q) :
    x*f*L^(bandExponent κ) * A ≤ B := by
  have he := rpow_le_rpow_of_exponent_le hL (show bandExponent κ ≤ 1 by
    rw [bandExponent,div_le_one (by positivity)]; linarith)
  rw [rpow_one] at he
  apply le_of_mul_le_mul_left _ hp
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ A*L*f by positivity)
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left he (show 0 ≤ p*x*f*A by positivity)]

variable {a : PriceScales} {α : ℝ} {i j : ℕ}

theorem rate_order (hi : price α i ≤ a.rate 0) (n : ℕ) :
    a.rate (index a α (i+n)) * (amplitude α i * 2^n * a.f) ≤
      a.rate (index a α i) * amplitude α (i+n) := by
  have hf := a.factor
  have h₁ := mul_le_mul_of_nonneg_right (index_upper a α (i+n))
    (mul_nonneg (mul_nonneg (amplitude_pos α i).le (by positivity : (0:ℝ) ≤ 2^n)) hf.le)
  have h₂ := mul_le_mul_of_nonneg_right (index_lower hi) (amplitude_pos α (i+n)).le
  apply h₁.trans (le_trans _ h₂)
  unfold price
  rw [pow_add]
  field_simp
  exact le_rfl

end Contact

end
end KPZ.Fields
