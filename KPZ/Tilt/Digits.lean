module

public import KPZ.Tilt.Table
import Mathlib.Tactic.NormNum

@[expose] public section

namespace KPZ.Tilt.Check

/-- Offset i occupies slot i+3.  A nonempty entry a has digit a+3. -/
def digit (s j : ℕ) := min 6 ((s >>> (3*j)) % 8)

def read (f : ℕ → ℕ) : State := fun i =>
  if i ∈ sites then (f (slot i) : ℤ) - 3 else -3

def decode (s : ℕ) := read (digit s)

def near (j : ℕ) := Nat.beq j 2 || Nat.beq j 4

def offDigit (s i j : ℕ) :=
  if Nat.beq (digit s i) 0 then digit s j
  else if Nat.beq j i then min 6 (digit s i + 1)
  else if Nat.beq j (i+1) || Nat.beq i (j+1) then max (digit s j) (digit s i)
  else digit s j

def stayDigit (s j : ℕ) := max (if near j then 2 else 0) (digit s j - 1)

def rightDigit (s j : ℕ) :=
  if Nat.beq j 2 then 5
  else if Nat.beq j 1 then max (digit s 2) 3
  else if Nat.beq j 6 then 0
  else digit s (j+1)

def leftDigit (s j : ℕ) :=
  if Nat.beq j 4 then 5
  else if Nat.beq j 5 then max (digit s 4) 4
  else if Nat.beq j 0 then 0
  else digit s (j-1)

def branch (s i : ℕ) : Option (ℕ → ℕ) :=
  if Nat.beq i 3 then some (stayDigit s)
  else if Nat.beq i 7 then if Nat.blt 3 (digit s 4) then none else some (rightDigit s)
  else if Nat.beq i 8 then if Nat.blt 3 (digit s 2) then none else some (leftDigit s)
  else if near i && Nat.blt 3 (digit s i) then none else some (offDigit s i)

theorem digit_le (s i : ℕ) : digit s i ≤ 6 := min_le_left _ _

theorem decode_bounds (s : ℕ) (i : ℤ) : -3 ≤ decode s i ∧ decode s i ≤ 3 := by
  unfold decode read
  have := digit_le s (slot i)
  split <;> omega

theorem decode_outside (s : ℕ) {i : ℤ} (h : i ∉ sites) : decode s i = -3 := by
  simp [decode,read,h]

theorem mem_sites {i : ℤ} : i ∈ sites ↔
    i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  simp [sites]

theorem near_eq (j : ℤ) : near (slot j) = true ↔ |j| = 1 := by
  simp only [near,slot,Bool.or_eq_true,Nat.beq_eq,Int.abs_eq_natAbs]
  omega

theorem off_eq (s : ℕ) {i : ℤ} (hi : i ∈ sites) :
    off (decode s) i = (branch s (slot i)).map read := by
  have hm := mem_sites.mp hi
  have h₃ : slot i ≠ 3 := by unfold slot; omega
  have h₇ : slot i ≠ 7 := by unfold slot; omega
  have h₈ : slot i ≠ 8 := by unfold slot; omega
  have h0 : decode s i = -3 ↔ digit s (slot i) = 0 := by
    simp [decode,read,hi]
  have hp : 0 < decode s i ↔ 3 < digit s (slot i) := by
    simp [decode,read,hi]
  simp only [off,branch,Nat.beq_eq,Nat.blt_eq,Bool.and_eq_true,near_eq,h₃,h₇,h₈,
    ite_false,h0,hp]
  split
  next hz =>
    simp only [hz,show ¬3 < (0 : ℕ) by decide,and_false,ite_false,Option.map_some]
    congr 1
    funext j
    simp [decode,read,offDigit,hz]
  next hz =>
    split
    · rfl
    simp only [Option.map_some,Option.some.injEq]
    funext j
    by_cases hj : j ∈ sites
    · have hm' := mem_sites.mp hj
      have hij : slot j = slot i ↔ j = i := by unfold slot; omega
      have hadj : slot j = slot i + 1 ∨ slot i = slot j + 1 ↔ |j-i| = 1 := by
        rw [Int.abs_eq_natAbs]; unfold slot; omega
      have hle := digit_le s (slot i)
      have hle' := digit_le s (slot j)
      simp only [emit,decode,read,hi,hj,ite_true,offDigit,Nat.beq_eq,Bool.or_eq_true,
        hz,ite_false,hij,hadj]
      split_ifs <;> omega
    · simp [emit,read,hj]

theorem stay_eq (s : ℕ) : some (stay (decode s)) = (branch s 3).map read := by
  change some _ = some (read (stayDigit s))
  rw [Option.some.injEq]
  funext j
  by_cases hj : j ∈ sites
  · have := digit_le s (slot j)
    simp only [stay,emit,decode,read,hj,ite_true,stayDigit,near_eq]
    split_ifs <;> omega
  · simp [stay,emit,read,hj]

theorem right_eq (s : ℕ) : step (decode s) 1 = (branch s 7).map read := by
  have hp : 0 < decode s 1 ↔ 3 < digit s 4 := by
    simp [decode,read,sites,slot]
  simp only [step,hp,branch,Nat.beq_eq,Nat.blt_eq,show (7 : ℕ) ≠ 3 by decide,ite_false,
    ite_true]
  split
  · rfl
  simp only [Option.map_some,Option.some.injEq]
  funext j
  by_cases hj : j ∈ sites
  · have h₁ := digit_le s 1
    have h₂ := digit_le s 2
    have h₅ := digit_le s 5
    have h₆ := digit_le s 6
    rcases mem_sites.mp hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [emit,decode,read,sites,rightDigit,slot] <;> omega
  · simp [emit,read,hj]

theorem left_eq (s : ℕ) : step (decode s) (-1) = (branch s 8).map read := by
  have hp : 0 < decode s (-1) ↔ 3 < digit s 2 := by
    norm_num [decode,read,sites,slot]
  simp only [step,hp,branch,Nat.beq_eq,Nat.blt_eq,show (8 : ℕ) ≠ 3 by decide,
    show (8 : ℕ) ≠ 7 by decide,ite_false,ite_true]
  split
  · rfl
  simp only [Option.map_some,Option.some.injEq]
  funext j
  by_cases hj : j ∈ sites
  · have h₀ := digit_le s 0
    have h₁ := digit_le s 1
    have h₄ := digit_le s 4
    have h₅ := digit_le s 5
    rcases mem_sites.mp hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [emit,decode,read,sites,leftDigit,slot] <;> omega
  · simp [emit,read,hj]

end KPZ.Tilt.Check
