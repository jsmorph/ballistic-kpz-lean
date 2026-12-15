module

public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set

abbrev Row (m : ℕ) := Fin m → ℝ

def Ordered (m : ℕ) (u : ℝ) : Set (Row m) := {x | Monotone x ∧ ∀ i, x i ∈ Icc 0 u}

def Same (u : ℝ) {m : ℕ} (x : Row m) : Set (Row m) :=
  univ.pi fun i : Fin m => Icc (x i) (Fin.snoc (α := fun _ => ℝ) x u i.succ)

def Short {m : ℕ} (y : Row (m+1)) : Set (Row m) :=
  univ.pi fun i : Fin m => Icc (y i.castSucc) (y i.succ)

def arm (u : ℝ) : {m : ℕ} → Row m → ℝ
  | 0, _ => 1
  | _+1, x => exp ((∑ i, x i)/2) *
      ∫ y in Same u x, exp (-(∑ i, y i)) *
        ∫ z in Short y, exp ((∑ i, z i)/2) * arm u z

theorem arm_zero (u : ℝ) (x : Row 0) : arm u x = 1 := rfl

theorem arm_succ (u : ℝ) {m : ℕ} (x : Row (m+1)) :
    arm u x = exp ((∑ i, x i)/2) *
      ∫ y in Same u x, exp (-(∑ i, y i)) *
        ∫ z in Short y, exp ((∑ i, z i)/2) * arm u z := rfl

end
end KPZ.Triangle
