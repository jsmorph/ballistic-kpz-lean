module

public import KPZ.Triangle.Arm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace KPZ.Schur

open MeasureTheory Real Matrix Set Triangle
open scoped NNReal
noncomputable section

variable {n m : ℕ} {u : ℝ}


def columns (f : Fin n → ℝ → ℝ) (x : Row n) := Matrix.of fun i j => f i (x j)

theorem integral_columns {f : Fin n → ℝ → ℝ} (hf : ∀ i, Continuous (f i))
    {w : Fin n → ℝ → ℝ} (hw : ∀ j, Continuous (w j)) (a b : Row n) :
    (∫ x in univ.pi (fun j => Icc (a j) (b j)), (∏ j, w j (x j)) * (columns f x).det) =
    (Matrix.of fun i j => ∫ t in Icc (a j) (b j), w j t * f i t).det := by
  let μ := fun j => volume.restrict (Icc (a j) (b j))
  have hm : (volume : Measure (Row n)).restrict (univ.pi fun j => Icc (a j) (b j)) =
      Measure.pi μ := Measure.restrict_pi_pi (fun _ => volume) _
  have mul (x : Row n) := Matrix.det_mul_row (fun i => w i (x i)) (columns f x)
  simp_rw [← mul]
  simp only [hm,Matrix.det_apply',columns,Matrix.of_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro σ _
    rw [integral_const_mul]
    exact congrArg (((σ.sign:ℤ) : ℝ) * ·)
      (integral_fintype_prod_eq_prod (μ := μ) (fun i t => w i t * f (σ i) t))
  · intro σ _
    apply Integrable.const_mul
    exact Integrable.fintype_prod (f := fun i t => w i t * f (σ i) t)
      fun i => ((hw i).mul (hf (σ i))).integrableOn_Icc

end
end KPZ.Schur
