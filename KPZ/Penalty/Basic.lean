module

public import KPZ.Split
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

abbrev Layer := ℤ → Bool
abbrev Block (n : ℕ) := Fin n → Layer
abbrev Word (n : ℕ) := Fin n → Move

scoped instance : Fintype Move :=
  ⟨{.stay,.left,.right},by intro a; cases a <;> simp⟩

def tau (Λ : ℕ) : ℝ≥0 := ((Λ:ℝ≥0)^10)⁻¹
def pay (Λ : ℕ) (z : Layer) (x : ℤ) (a : Move) : ℝ :=
  if z x then a.reward else if a = .stay then 0 else -(Λ:ℝ)

def reward (Λ : ℕ) : {n : ℕ} → Block n → ℤ → Word n → ℝ
  | 0, _, _, _ => 0
  | _+1, z, x, w => pay Λ (z 0) x (w 0) + reward Λ (Fin.tail z) ((w 0).dest x) (Fin.tail w)

def offset {n : ℕ} (w : Word n) := disp (List.ofFn w)

def gain (Λ : ℕ) {n : ℕ} (z : Block n) (x y : ℤ) : ℝ :=
  sSup ((reward Λ z x) '' {w | x + offset w = y})

def tilt (Λ : ℕ) {n : ℕ} (z : Block n) (x : ℤ) (p : ℝ) : ℝ :=
  sSup (Set.range (fun w => reward Λ z x w + p*offset w))

theorem tau_pos {Λ : ℕ} (hΛ : 0 < Λ) : 0 < tau Λ := by unfold tau; positivity

variable {Λ n : ℕ}

@[simp] theorem reward_zero (z : Block 0) (x : ℤ) (w : Word 0) : reward Λ z x w = 0 := rfl

theorem reward_succ (z : Block (n+1)) (x : ℤ) (w : Word (n+1)) :
    reward Λ z x w =
      pay Λ (z 0) x (w 0) + reward Λ (Fin.tail z) ((w 0).dest x) (Fin.tail w) := rfl

@[simp] theorem offset_zero (w : Word 0) : offset w = 0 := by simp [offset]

theorem offset_succ (w : Word (n+1)) :
    offset w = (w 0).dest 0 + offset (Fin.tail w) := by
  rw [offset,List.ofFn_succ,disp_cons]
  rfl

end
end KPZ.Penalty
