module

public import KPZ.Schur.Rows

@[expose] public section

namespace KPZ.Schur

open MeasureTheory Real Matrix Set Triangle
open scoped NNReal
noncomputable section

variable {n m : ℕ} {u : ℝ}

open Laguerre

theorem det_adjacent (M V : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (h₀ : ∀ j, V 0 j = M 0 j)
    (hs : ∀ (i : Fin m) j, V i.succ j = M i.succ j + M i.castSucc j) :
    V.det = M.det := by
  let L : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
    1 + Matrix.of fun i j => if j.val+1 = i.val then 1 else 0
  have hl : L.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [L,hij.ne,show j.val+1 ≠ i.val by omega]
  have he : V = L * M := by
    ext i j
    unfold L
    rw [Matrix.add_mul,Matrix.one_mul,
      Matrix.add_apply,Matrix.mul_apply]
    induction i using Fin.cases with
    | zero => simp [h₀]
    | succ i =>
      have hi (k : Fin (m+1)) : k.val+1 = i.succ.val ↔ k = i.castSucc := by
        simp [Fin.ext_iff]
      simp only [hs,Matrix.of_apply,hi,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
  rw [he,Matrix.det_mul,det_of_isLowerTriangular L hl]
  simp [L]

theorem det_lastRow (u : ℝ) (x : Row (m+1)) :
    (columns (lastRow u) x).det =
      (columns (fun i : Fin (m+1) => outward u i.val) x).det := by
  let M := columns (fun i : Fin (m+1) => inward u i.val) x
  apply (det_adjacent M (columns (lastRow u) x) (fun _ => rfl) (fun _ _ => rfl)).trans
  exact det_adjacent (columns (fun i : Fin (m+1) => outward u i.val) x) M
    (fun _ => inward_zero _ _) (fun _ _ => inward_succ _ _ _)

theorem det_reflected (u : ℝ) (x : Row (m+1)) :
    exp ((∑ i, x i)/2) * (columns (lastRow u) x).det =
      (columns (fun i : Fin (m+1) => reflected u i.val) x).det := by
  rw [det_lastRow,Finset.sum_div,Real.exp_sum,← Matrix.det_mul_row]
  congr 1
  ext i j
  exact outward_eq _ _ _

end
end KPZ.Schur
