module

public import KPZ.GOE.Sample
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic

@[expose] public section

namespace KPZ.GOE

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal
noncomputable section

open TauCeti.Probability

variable {m : ℕ}

theorem matrix_fromArray (g : ArraySample m) :
    (matrix (fromArray g)).map Complex.ofReal =
      ((Real.sqrt (m+1:ℕ) : ℝ) : ℂ) • gaussianEnsemble 1 (m+1) g := by
  have h : ((Real.sqrt (m+1:ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext i j
  rw [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,matrix,Matrix.of_apply,fromArray]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [gaussianEnsemble_apply_of_lt_of_eq_one g rfl hij,
      ← mul_assoc,mul_inv_cancel₀ h,one_mul]
    simp [entry,min_eq_left hij.le,max_eq_right hij.le,hij.ne]
  · rw [gaussianEnsemble_apply_self_of_eq_one g rfl i,
      ← mul_assoc,mul_inv_cancel₀ h,one_mul]
    simp [entry]
  · rw [gaussianEnsemble_apply_of_gt_of_eq_one g rfl hij,
      ← mul_assoc,mul_inv_cancel₀ h,one_mul]
    simp [entry,min_eq_right hij.le,max_eq_left hij.le,hij.ne]

theorem edge_scale (u a : ℝ) (hu : 0 < u) :
    u^(1/6:ℝ) * (√u * a - 2*√u) = u^(2/3:ℝ) * (a-2) := by
  rw [show (2/3:ℝ) = 1/6+1/2 by norm_num,rpow_add hu,← sqrt_eq_rpow]
  ring

end
end KPZ.GOE
