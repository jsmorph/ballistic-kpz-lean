module

public import KPZ.FreeWindow.Cell

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

variable {τ : ℝ} {l h : ℕ}

structure Rounding (τ a d : ℝ) (n : ℕ) where
  left : ℕ
  right : ℕ
  time : ℕ → ℝ
  mono : Monotone time
  order : left ≤ right
  within : right ≤ n
  start : time left = a
  finish : time right = d
  lower : ∀ l : ℕ, left ≤ l → l < right → τ+l ≤ time l
  upper : ∀ l : ℕ, left ≤ l → l < right → time (l+1) ≤ τ+((l:ℝ)+1)
  origin : |a-(τ+left)| ≤ 1
  excess : (right:ℝ)-left-(d-a) ∈ Icc 0 2

theorem rounding (ha : τ ≤ a) (had : a ≤ d) (hd : d ≤ τ+n) :
    Nonempty (Rounding τ a d n) := by
  let i := ⌊a-τ⌋₊
  let j := ⌈d-τ⌉₊
  have hi : (i:ℝ) ≤ a-τ := Nat.floor_le (sub_nonneg.mpr ha)
  have hi' : a-τ < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : d-τ ≤ (j:ℝ) := Nat.le_ceil _
  have hj' : (j:ℝ) < d-τ+1 := Nat.ceil_lt_add_one (by linarith)
  have hij : (i:ℝ) ≤ j := by linarith
  let t (l : ℕ) := max a (min d (τ+l))
  refine ⟨i,j,t,?_,by exact_mod_cast hij,Nat.ceil_le.mpr (by linarith),?_,?_,?_,?_,?_,?_⟩
  · intro l l' h
    exact max_le_max le_rfl (min_le_min le_rfl (by gcongr))
  · exact max_eq_left ((min_le_right _ _).trans (by linarith))
  · unfold t
    rw [min_eq_left (by linarith : d ≤ τ+(j:ℝ)),max_eq_right had]
  · intro l _ hl
    have h : (l:ℝ)+1 ≤ j := by exact_mod_cast hl
    exact le_max_of_le_right (le_min (by linarith) le_rfl)
  · intro l hl _
    have h : (i:ℝ) ≤ l := by exact_mod_cast hl
    unfold t
    rw [Nat.cast_succ]
    exact max_le (by linarith) (min_le_right _ _)
  · rw [abs_le]
    constructor <;> linarith
  · constructor <;> linarith

theorem Rounding.position (z : Rounding τ a d n) (hl : z.left ≤ l) (hl' : l ≤ z.right) :
    z.time l ∈ Icc a d := by
  exact ⟨z.start.ge.trans (z.mono hl),(z.mono hl').trans z.finish.le⟩

end
end KPZ.FreeWindow
