module

public import KPZ.Folded.Packed

@[expose] public section

namespace KPZ.Folded.Packed

private theorem digit_mod (s : ℕ) {j : ℕ} (hj : j < 14) :
    digit (s % 2^42) j = digit s j := by
  have hd : 2^(3*j)*8 ∣ 2^42 := by
    rw [show (8:ℕ) = 2^3 from rfl,← Nat.pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  simp only [digit,Nat.shiftRight_eq_div_pow,← Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ hd]

theorem digit_rotate {s r j : ℕ} (hs : s < 2^42) (hr : r < 14) (hj : j < 14) :
    digit (rotate s r) j = digit s ((r+j)%14) := by
  rw [rotate,digit_mod _ hj,Nat.mul_add,Nat.mul_one,Nat.add_comm (s*2^42)]
  change (s+s*2^42) >>> (3*r) >>> (3*j) % 8 = _
  rw [← Nat.shiftRight_add,← Nat.mul_add]
  by_cases h : r+j < 14
  · change digit (s+s*2^42) (r+j) = _
    rw [Nat.mod_eq_of_lt h,← digit_mod (s+s*2^42) h,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hs]
  have he : 3*(r+j) = 42+3*(r+j-14) := by omega
  rw [he,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 42,
    Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hs,Nat.zero_add,
    Nat.mod_eq_sub_mod (show r+j ≥ 14 by omega),
    Nat.mod_eq_of_lt (show r+j-14 < 14 by omega)]
  rfl

theorem valid_digit {s j : ℕ} (hs : valid s = true) (hj : j < 14) :
    digit (word s) j ≤ 5 ∧ digit (raised s) j = min (digit (word s) j+1) 5 ∧
      digit (mirror s) (13-j) = digit (word s) j := by
  have h := FiniteCheck.of_every hs j hj
  simpa only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,and_assoc] using h

private theorem rotate_equivalent {s : ℕ} (hs : s < 2^42) (e : ℕ) :
    Equivalent (fun j : Fin 14 => digit (rotate s (e%14)) j) (fun j => digit s j) := by
  obtain ⟨σ,hσ,he⟩ := Check.transform_perm (W := 14) (e%14)
  refine ⟨σ,hσ,fun j => ?_⟩
  have hm := Nat.mod_lt e (by decide : 0 < 14)
  simp [digit_rotate hs hm j.isLt,he,Check.transform,Nat.div_eq_of_lt hm]

theorem oriented_correct {t : ℕ} (ht : valid t = true) (e : ℕ) :
    Equivalent (fun j : Fin 14 => digit (oriented t e) j) (state t) := by
  unfold oriented
  by_cases h : Nat.blt (e%28) 14 = true
  · simp only [ite_eq_left h]
    exact rotate_equivalent (s := word t) (Nat.mod_lt _ (by decide : 0 < 2^42)) e
  simp only [ite_eq_right h]
  refine (rotate_equivalent (s := mirror t) (Nat.mod_lt _ (by decide : 0 < 2^42)) e).trans ?_
  obtain ⟨σ,hσ,he⟩ := Check.transform_perm (W := 14) 27
  refine ⟨σ,hσ,fun j => ?_⟩
  have hj := he j
  change (σ j).val = (14-j.val+13)%14 at hj
  have hd := (valid_digit ht (σ j).isLt).2.2
  rw [show 13-(σ j).val = j.val by omega] at hd
  exact hd

end KPZ.Folded.Packed
