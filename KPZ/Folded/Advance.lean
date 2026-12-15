module

public import KPZ.Folded.Rotations

@[expose] public section

namespace KPZ.Folded.Packed

private theorem low_digits (x : ℕ) {a b c : ℕ} (ha : a < 8) (hb : b < 8) (hc : c < 8)
    (j : ℕ) :
    digit ((x >>> 9)*512 + a + b*8 + c*64) j =
      if j = 0 then a else if j = 1 then b else if j = 2 then c else digit x j := by
  let y := (x >>> 9)*512 + a + b*8 + c*64
  match j with
  | 0 =>
    change digit y 0 = a
    rw [digit,Nat.shiftRight_zero]
    omega
  | 1 =>
    change digit y 1 = b
    rw [digit,Nat.shiftRight_eq_div_pow]
    change y / 8 % 8 = b
    omega
  | 2 =>
    change digit y 2 = c
    rw [digit,Nat.shiftRight_eq_div_pow]
    change y / 64 % 8 = c
    omega
  | j+3 =>
    have he : y >>> 9 = x >>> 9 := by
      rw [Nat.shiftRight_eq_div_pow y 9]
      change y / 512 = x >>> 9
      omega
    change digit y (j+3) = digit x (j+3)
    rw [digit,digit,Nat.mul_add,Nat.add_comm (3*j),Nat.shiftRight_add,Nat.shiftRight_add,
      show 3*3 = 9 from rfl,he]

private theorem center_update (y z : ℕ)
    (hy : ∀ j : Fin 14, digit y j ≤ 5)
    (hz : ∀ j : Fin 14, digit z j = min (digit y j+1) 5) :
    let a := digit y 1
    let u := if Nat.blt 4 a then y
      else if Nat.beq a 0 then (z >>> 9)*512 + 65
      else (y >>> 9)*512 + min (digit y 0) a + (a-1)*8 + min (digit y 2) a * 64
    update 4 (fun j => digit y j) (1 : Fin 14) = fun j : Fin 14 => digit u j := by
  funext j
  simp only [update,gain,Fin.val_one,Nat.blt_eq,Nat.beq_eq]
  by_cases h4 : 4 < digit y 1
  · simp only [ite_eq_left h4]
  simp only [ite_eq_right h4]
  have hn : (j = 1+1 ∨ 1 = j+1) ↔ j.val = 0 ∨ j.val = 2 := by
    rw [Fin.ext_iff,Fin.ext_iff,Fin.val_add,Fin.val_add,Fin.val_one]
    omega
  simp only [hn]
  simp only [Fin.ext_iff,Fin.val_one]
  by_cases h : digit y 1 = 0
  · simp only [ite_eq_left h]
    rw [show (z >>> 9)*512+65 = (z >>> 9)*512+1+0*8+1*64 by omega,
      low_digits z (by decide) (by decide) (by decide),hz j]
    split_ifs <;> omega
  · simp only [ite_eq_right h]
    rw [low_digits y (by omega) (by omega) (by omega)]
    have hb := hy j
    split_ifs <;> grind

theorem advance_correct {s : ℕ} (hs : valid s = true) (i : Fin 14) :
    Equivalent (update 4 (state s) i) (fun j : Fin 14 => digit (advance s i) j) := by
  let r := i - 1
  have hr : r.val = (i.val+13)%14 := by rw [Fin.val_sub,Fin.val_one]; omega
  let y := rotate (word s) r
  let z := rotate (raised s) r
  have hy (j : Fin 14) : digit y j = state s (r+j) :=
    digit_rotate (Nat.mod_lt _ (by decide)) r.isLt j.isLt
  have hb (j : Fin 14) : digit y j ≤ 5 := by
    rw [hy]
    exact (valid_digit hs (r+j).isLt).1
  have hz (j : Fin 14) : digit z j = min (digit y j + 1) 5 := by
    rw [hy]
    exact (digit_rotate (s := raised s) (Nat.mod_lt _ (by decide)) r.isLt j.isLt).trans
      (valid_digit hs (r+j).isLt).2.1
  let σ := Equiv.addLeft (-r)
  have hσ : PreservesCycle σ := by
    intro j k
    change _ ↔ (-r+k = -r+j+1 ∨ -r+j = -r+k+1)
    rw [add_assoc,add_assoc,add_right_inj,add_right_inj]
  have hi : σ i = 1 := by
    change -(i - 1)+i = 1
    rw [neg_sub,sub_add_cancel]
  have he (j : Fin 14) : state s j = digit y (σ j) := by
    rw [hy]
    change state s j = state s (r+(-r+j))
    rw [add_neg_cancel_left]
  have h := update_equivalent 4 (e := fun j => digit y j) σ hσ he i
  rw [hi,center_update y z hb hz] at h
  unfold advance
  rw [← hr]
  exact h

end KPZ.Folded.Packed
