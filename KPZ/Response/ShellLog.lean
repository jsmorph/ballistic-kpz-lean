module

public import KPZ.Response.ShellCapacity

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

def dyad (k : ℕ) : ℝ≥0 := 2^k

theorem dyad_ge (k : ℕ) : 1 ≤ dyad k := one_le_pow₀ (by norm_num)

theorem dyad_pos (k : ℕ) : 0 < dyad k := zero_lt_one.trans_le (dyad_ge _)

theorem dyad_mono : Monotone dyad := fun _ _ h => pow_le_pow_right₀ (by norm_num) h

theorem dyad_real (k : ℕ) : (dyad k:ℝ) = 2^k := by simp [dyad]

def size (Z : ℝ) (k l : ℕ) (B : ℝ) := severity Z k l + log 3 + log (2+B)

def logFactor (Z : ℝ) := Z / log 2 + 2

variable {j k l : ℕ} {B Z x : ℝ} {s t R : ℝ≥0}

theorem size_ge (hZ : 1 ≤ Z) (hB : 0 ≤ B) (k l : ℕ) : 1 ≤ size Z k l B :=
  (severity_ge hZ k l).trans ((le_add_of_nonneg_right (log_nonneg (by norm_num : (1:ℝ) ≤ 3))).trans
    (le_add_of_nonneg_right (log_two_add hB)))

theorem logFactor_pos (hZ : 1 ≤ Z) : 0 < logFactor Z := by
  have hz := zero_lt_one.trans_le hZ
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  unfold logFactor
  positivity

theorem shift_severity (hZ : 1 ≤ Z) (h : j ≤ k) (ht : 0 < t) (hs : t ≤ dyad j) (l : ℕ) :
    severity Z j l ≤ severity Z k l + Z/log 2 * log ((dyad k:ℝ)/t) := by
  have hn : (((j:ℤ)-l).natAbs:ℝ) ≤ (((k:ℤ)-l).natAbs:ℝ)+(k:ℝ)-j := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show ((j:ℤ)-l).natAbs+j ≤ ((k:ℤ)-l).natAbs+k by omega)
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have ht' := NNReal.coe_pos.mpr ht
  have hh := log_le_log ht' (NNReal.coe_le_coe.mpr hs)
  rw [dyad_real,log_pow] at hh
  have hz := (zero_lt_one.trans_le hZ).le
  rw [log_div (NNReal.coe_pos.mpr (dyad_pos _)).ne' ht'.ne',dyad_real,log_pow]
  unfold severity
  have he : Z / log 2 * ((k:ℝ)*log 2 - j*log 2) = Z*((k:ℝ)-j) := by field_simp
  linarith only [he,mul_le_mul_of_nonneg_left hh (div_nonneg hz h₂.le),
    mul_le_mul_of_nonneg_left hn hz]

theorem position_price (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ R)
    (hB : 0 ≤ B) (hx : |x| ≤ B*spatialWidth R) :
    log (2+|x|/spatialWidth s) ≤ log (2+B) + log ((R:ℝ)/t) := by
  have hs₀ := ht.trans_le hts
  have hR₀ := hs₀.trans_le hs
  have ht' := NNReal.coe_pos.mpr ht
  have hs' := NNReal.coe_pos.mpr hs₀
  have hR' := NNReal.coe_pos.mpr hR₀
  have hw := spatialWidth_pos hs₀
  have hw' := spatialWidth_pos hR₀
  have h₁ : spatialWidth R / spatialWidth s ≤ (R:ℝ)/t := by
    have hh := (spatialWidth_ratio hs₀ hs).1
    rw [div_le_div_iff₀ hR' hw'] at hh
    rw [div_le_div_iff₀ hw ht']
    linarith only [hh,mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hts) hw'.le]
  have h₂ : 1 ≤ (R:ℝ)/t := (one_le_div ht').mpr (NNReal.coe_le_coe.mpr (hts.trans hs))
  rw [← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  have h₃ : |x|/spatialWidth s ≤ B*((R:ℝ)/t) := by
    refine (div_le_div_of_nonneg_right hx hw.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₁ hB
  linarith only [h₂,h₃]

theorem weight_price (hZ : 1 ≤ Z) (hB : 0 ≤ B) (hj : j ≤ k)
    (ht : 0 < t) (hs : t ≤ dyad j) (hx : |x| ≤ B*spatialWidth (dyad k)) (l : ℕ) :
    Comparison.Shape.weight (dyad j) t x (severity Z j l) ≤ size Z k l B +
      logFactor Z * log ((dyad k:ℝ)/t) := by
  have h := dyad_mono hj
  have ht' := NNReal.coe_pos.mpr ht
  have hs' := NNReal.coe_pos.mpr (dyad_pos j)
  have hR := NNReal.coe_pos.mpr (dyad_pos k)
  have h₁ : log (2+(dyad j:ℝ)/t) ≤ log 3 + log ((dyad k:ℝ)/t) := by
    rw [← log_mul (by norm_num) (by positivity)]
    refine log_le_log (by positivity) ?_
    have h₂ : 1 ≤ (dyad j:ℝ)/t := (one_le_div ht').mpr (NNReal.coe_le_coe.mpr hs)
    linarith only [h₂,div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr h) ht'.le]
  unfold Comparison.Shape.weight size logFactor
  linarith only [shift_severity hZ hj ht hs l,position_price ht hs h hB hx,h₁]

end Shell

end Coordinates

end Response

end
end KPZ
