module

public import KPZ.Response.ShellWindow

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

namespace ComparisonData

variable {d : ComparisonData} {j k l D : ℕ} {S : Set ℝ} {y : Input} {a b B H : ℝ}

def discount (d : ComparisonData) := (1/2:ℝ)^d.γ

theorem discount_pos (d : ComparisonData) : 0 < d.discount := by unfold discount; positivity

theorem discount_lt (d : ComparisonData) : d.discount < 1 :=
  rpow_lt_one (by norm_num) (by norm_num) d.decay

theorem sum_le (d : ComparisonData) (j k : ℕ) :
    d.sum j k ≤ d.ratio j k / (1-d.discount) := by
  rw [le_div_iff₀ (sub_pos.mpr d.discount_lt)]
  induction j with
  | zero =>
    simp only [sum,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
    linarith only [mul_pos (d.ratio_pos 0 k) d.discount_pos]
  | succ j ih =>
    have h : d.ratio j k = d.ratio (j+1) k * d.discount := by
      unfold ratio discount
      rw [← mul_rpow (by positivity) (by norm_num),dyad_real j,dyad_real (j+1),
        pow_succ,show (2:ℝ)^j*2/(dyad k)*(1/2) = 2^j/dyad k by ring]
    rw [h] at ih
    rw [sum,Finset.sum_range_succ,← sum]
    linarith only [ih]

def constant (d : ComparisonData) :=
  2*overhead*charge d.C (logFactor d.Z) d.p d.c d.γ / (1-d.discount)

theorem constant_pos (d : ComparisonData) : 0 < d.constant := by
  have h₁ := zero_lt_one.trans_le overhead_one
  have h₂ := charge_pos d.large (logFactor_pos d.confidence) d.exponent d.growth d.decay
  exact div_pos (by positivity) (sub_pos.mpr d.discount_lt)

def error (d : ComparisonData) (k l : ℕ) (B H : ℝ) :=
  d.constant * (size d.Z k l B)^d.p * (H/dyad k)^d.γ * beta (dyad k)

theorem error_pos (d : ComparisonData) (k l : ℕ) (hB : 0 ≤ B) (hH : 0 < H) :
    0 < d.error k l B H := by
  have h₁ := d.constant_pos
  have h₂ := zero_lt_one.trans_le (size_ge d.confidence hB k l)
  have h₃ := NNReal.coe_pos.mpr (dyad_pos k)
  have h₄ := beta_pos (dyad k)
  unfold error
  positivity

/-- The combined error for intervals of duration at most H. -/
theorem estimate (hy : Sampled S y) (hq : ∀ q : ℚ, (q:ℝ) ∈ S)
    (h : Controlled S d.ε d.C d.p d.Z D l y)
    (hk : k < D) (hB : 0 ≤ B) (hH : 1 ≤ H)
    (ha : a ∈ S) (hb : b ∈ S) (hl : -(dyad k:ℝ) ≤ a) (hab : a < b) (hr : b ≤ dyad k)
    (ht : b-a ≤ H) : EstimateOn y d.ε (dyad k) B a b (d.error k l B H) := by
  rw [dyad_real] at hl hr
  have h₀ := window hy hq h hk hB hH le_rfl ha hb hl hab hr ht
  have h₁ := d.base_pos k l hB (zero_lt_one.trans_le hH)
  have h₂ := mul_le_mul_of_nonneg_left (d.sum_le k k)
    (by positivity : 0 ≤ 2*d.base k l B H)
  have h₃ := NNReal.coe_pos.mpr (dyad_pos k)
  rw [ratio,div_self h₃.ne',one_rpow] at h₂
  apply h₀.mono
  refine h₂.trans_eq ?_
  unfold base error constant
  ring

end ComparisonData

end Shell

end Coordinates

end Response

end
end KPZ
