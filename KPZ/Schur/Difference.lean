module

public import KPZ.Schur.Integrate
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

namespace KPZ.Schur

open MeasureTheory Real Matrix Set Triangle
open scoped NNReal
noncomputable section

variable {n m : ℕ} {u : ℝ}

def diff (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of fun i j => if i.val+1 = j.val then 1 else 0

theorem det_diff (n : ℕ) : (diff n).det = 1 := by
  have hd : (diff n).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [diff,hij.ne',show i.val+1 ≠ j.val by omega]
  rw [det_of_isUpperTriangular hd]
  simp [diff]

variable (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) (j : Fin n)

theorem diff_zero : (M * diff (n+1)) i 0 = M i 0 := by
  rw [diff,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,Matrix.mul_apply]
  simp

theorem diff_succ : (M * diff (n+1)) i j.succ = M i j.succ - M i j.castSucc := by
  rw [diff,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,Matrix.mul_apply]
  have he (k : Fin (n+1)) : k.val+1 = j.succ.val ↔ k = j.castSucc := by simp [Fin.ext_iff]
  simp only [Matrix.of_apply,he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem diff_last : (M * (diff (n+1))ᵀ) i (Fin.last n) = M i (Fin.last n) := by
  rw [diff,transpose_sub,transpose_one,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,Matrix.mul_apply]
  have he (k : Fin (n+1)) : (Fin.last n).val+1 ≠ k.val := (Nat.ne_of_gt k.isLt)
  simp only [transpose_apply,Matrix.of_apply,he,ite_false,mul_zero,Finset.sum_const_zero,sub_zero]

theorem diff_cast :
    (M * (diff (n+1))ᵀ) i j.castSucc = M i j.castSucc - M i j.succ := by
  rw [diff,transpose_sub,transpose_one,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,Matrix.mul_apply]
  have he (k : Fin (n+1)) : j.castSucc.val+1 = k.val ↔ k = j.succ := by simp [Fin.ext_iff,eq_comm]
  simp only [transpose_apply,Matrix.of_apply,he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem det_head (h : ∀ k, M 0 k = 1) :
    M.det = (Matrix.of fun i j : Fin n =>
      M i.succ j.succ - M i.succ j.castSucc).det := by
  rw [← mul_one M.det,← det_diff (n+1),← Matrix.det_mul,det_succ_row_zero,
    Fin.sum_univ_succ]
  simp only [diff_zero,diff_succ,h,sub_self,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,
    Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
  congr 1
  ext i j
  exact diff_succ M _ _

theorem det_tail (V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hl : ∀ i, V i (Fin.last n) = M i (Fin.last n))
    (hc : ∀ i (j : Fin n), V i j.castSucc = M i j.castSucc - M i j.succ) :
    V.det = M.det := by
  have hv : V = M * (diff (n+1))ᵀ := by
    ext i j
    induction j using Fin.lastCases with
    | last => rw [diff_last,hl]
    | cast => rw [diff_cast,hc]
  rw [hv,Matrix.det_mul,det_transpose,det_diff,mul_one]

end
end KPZ.Schur
