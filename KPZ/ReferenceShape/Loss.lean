module

public import KPZ.ReferenceShape.Grid

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}
open ReferenceSpatial ReferenceCompact

variable {l : ℤ} {D R : ℝ} {w : State}
open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics

variable {τ : Time} {Q : FieldLaw} {γ : ProbabilityMeasure Realization} {n : ℕ}
open Calibration (cellParameter cellParameter_ge)

variable {ε C : ℝ} {F : Passage}

theorem cell_log (hi : |x-i| ≤ 1) (hz : |x-z| ≤ d) (hd : 0 ≤ d) :
    log (1+|(i:ℝ)|) ≤ log (2+|z|) + log (1+d) := by
  have hu : |(i:ℝ)| ≤ 1+|z|+d := by
    rw [abs_le]
    obtain ⟨ha,hb⟩ := abs_le.mp hi
    obtain ⟨hc,he⟩ := abs_le.mp hz
    constructor <;> linarith only [ha,hb,hc,he,le_abs_self z,neg_le_abs z]
  rw [← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by nlinarith only [hu,hd,mul_nonneg (abs_nonneg z) hd])

theorem log_square (hd : 0 ≤ d) : log (1+d)^2 ≤ 4*(1+d) := by
  have hl := log_le_sub_one_of_pos (show 0 < √(1+d) by positivity)
  rw [log_sqrt (by positivity)] at hl
  have he : 0 ≤ log (1+d) := log_nonneg (by linarith)
  have ht := pow_le_pow_left₀ he (show log (1+d) ≤ 2*√(1+d) by linarith) 2
  rwa [mul_pow,sq_sqrt (by positivity),show (2:ℝ)^2 = 4 by norm_num] at ht

theorem parameter_bound (hi : |x-i| ≤ 1) (hj : |y-j| ≤ 1)
    (hz : z = x ∨ z = y) (hr : 1 ≤ r) :
    cellParameter (cellParameter r i) j ^ 2 ≤
      32*(r+log (2+|z|))^2 + 128*(1+|y-x|) := by
  have hx : |x-z| ≤ |y-x| := by rcases hz with rfl|rfl <;> simp [abs_sub_comm]
  have hy : |y-z| ≤ |y-x| := by rcases hz with rfl|rfl <;> simp
  have ha := cell_log hi hx (abs_nonneg _)
  have hb := cell_log hj hy (abs_nonneg _)
  have he := (zero_le_one.trans hr).trans ((cellParameter_ge r i).trans (cellParameter_ge _ j))
  have hu : cellParameter (cellParameter r i) j ≤ 4*((r+log (2+|z|))+log (1+|y-x|)) := by
    unfold cellParameter
    linarith only [ha,hb,hr]
  apply (pow_le_pow_left₀ he hu 2).trans
  linarith only [sq_nonneg (r+log (2+|z|)-log (1+|y-x|)),log_square (abs_nonneg (y-x))]

theorem cell_diff (hi : |x-i| ≤ 1) (hj : |y-j| ≤ 1) :
    width i j ≤ |y-x|+4 ∧ |(y-x)^2-((j:ℝ)-i)^2| ≤ 4*(1+|y-x|) := by
  have hh : |(y-x)-((j:ℝ)-i)| ≤ 2 := by
    obtain ⟨ha,hb⟩ := abs_le.mp hi
    obtain ⟨hc,he⟩ := abs_le.mp hj
    rw [abs_le]; constructor <;> linarith
  have ht := abs_sub_le (j:ℝ) (y-x+i) i
  rw [add_sub_cancel_right,show (j:ℝ)-(y-x+i) = -((y-x)-(j-i)) by ring,abs_neg] at ht
  refine ⟨by unfold width; linarith,?_⟩
  rw [sq_sub_sq,abs_mul,mul_comm]
  apply (mul_le_mul hh (abs_add_le _ _) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans
  linarith only [ht,hh]

theorem loss (hi : |x-i| ≤ 1) (hj : |y-j| ≤ 1)
    (hz : z = x ∨ z = y) (hr : 1 ≤ r) :
    3*slack (cellParameter (cellParameter r i) j) (width i j) +
      |(y-x)^2-((j:ℝ)-i)^2| ≤ 10000000000*((r+log (2+|z|))^2+|y-x|) := by
  obtain ⟨ha,hb⟩ := cell_diff hi hj
  have ht : 1 ≤ r+log (2+|z|) := hr.trans
    (le_add_of_nonneg_right (log_nonneg (by linarith [abs_nonneg z])))
  unfold slack
  linarith only [ha,hb,parameter_bound hi hj hz hr,one_le_pow₀ ht (n := 2),abs_nonneg (y-x)]

end
end KPZ.ReferenceShape
