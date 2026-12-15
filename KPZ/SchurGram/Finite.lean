module

public import KPZ.SchurGram.Reflected
public import KPZ.Laguerre.Convolution

@[expose] public section

namespace KPZ.Schur

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set Matrix Triangle
variable {n m : ℕ} {u : ℝ} {f : Fin n → ℝ → ℝ} {x : Row n}
open Laguerre

def block (m : ℕ) (u : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => entry u i.val j.val

theorem reflected_entry (hu : 0 ≤ u) (i j : Fin m) :
    (∫ x in Icc 0 u, reflected u i x * reflected u j x) = (1 - block m u) i j := by
  rw [reflected_inner hu,convolution hu,Matrix.sub_apply,Matrix.one_apply,block,Matrix.of_apply,
    entry]
  simp only [Fin.val_inj]
  ring

theorem reflected_det (m : ℕ) (hu : 0 ≤ u) :
    (∫ x in Ordered m u, (columns (fun i : Fin m => reflected u i.val) x).det^2) =
      (1 - block m u).det := by
  rw [gram (fun _ => continuous_reflected _ _)]
  exact congrArg Matrix.det (Matrix.ext fun i j => reflected_entry hu i j)

end
end KPZ.Schur
