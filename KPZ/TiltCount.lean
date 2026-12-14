module

public import KPZ.TiltWeight

@[expose] public section

namespace KPZ

namespace Tilt

open Finset Real
noncomputable section

variable {B : Box} {r : History} {x y i : ℤ} {a : State}

def zone (x : ℤ) := insert x (sites.image (x + ·))

theorem zone_center (x : ℤ) : x ∉ sites.image (x + ·) := by
  intro h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  exact active_ne_zero hi (by omega)

theorem card_zone (x : ℤ) : (zone x).card = 7 := by
  rw [zone,card_insert_of_notMem (zone_center _),card_image_of_injective _ (add_right_injective _)]
  decide

theorem zone_subset (x : ℤ) : zone x ⊆ window x 3 := by
  intro y hy
  rw [mem_window]
  rcases mem_insert.mp hy with rfl|hm
  · simp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  simp [sites] at hj
  omega

theorem not_in_zone (h : y ∉ zone x) : y ≠ x ∧ y-x ∉ sites := by
  refine ⟨fun e => h (mem_insert.mpr (Or.inl e)),fun he => ?_⟩
  exact h (mem_insert.mpr (Or.inr (mem_image.mpr ⟨y-x,he,by omega⟩)))

theorem zone_sum (x : ℤ) (f : ℤ → ℝ) :
    ∑ y ∈ zone x, f y = f x + ∑ i ∈ sites, f (x+i) := by
  rw [zone,sum_insert (zone_center _),sum_image (add_right_injective _).injOn]

theorem Bound.combine (p : Bound) (ha : p.valid a) :
    q * p.b (stay a) + q * weight p.b (step a 1) + q⁻¹ * weight p.b (step a (-1)) +
      ∑ i ∈ sites, (weight p.b (off a i) : ℝ) ≤ (7+rate)*p.b a := by
  have h := Nat.cast_lt (α := ℝ) |>.mpr (p.bound a ha)
  push_cast at h
  unfold q rate
  norm_num
  linarith

def testBound (p : Bound) (B : Box) (n : ℕ) :=
  ∀ (a : State), p.valid a → ∀ x : ℤ,
    ∑ r ∈ words B n, amount B a r x ≤ (p.b a : ℝ) * (B.card + rate)^n

variable {p : Bound} {n : ℕ}

theorem testBound.optional (h : testBound p B n) {u : Option State}
    (hu : ∀ a, u = some a → p.valid a) (x : ℤ) :
    ∑ r ∈ words B n, continued B u r x ≤ (weight p.b u : ℝ) * (B.card + rate)^n := by
  cases u
  · simp [continued,weight]
  next a => exact h a (hu _ rfl) x

theorem testBound.center (h : testBound p B n) (ha : p.valid a) (x : ℤ) :
    ∑ r ∈ words B n, amount B a (x :: r) x ≤
      (q * p.b (stay a) + q * weight p.b (step a 1) + q⁻¹ * weight p.b (step a (-1))) *
        (B.card + rate)^n := by
  apply le_trans (sum_le_sum fun r _ => amount_ring (B := B) (a := a) (x := x) (r := r))
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h _ (p.stay_valid a ha) x) q_pos.le)
    (mul_le_mul_of_nonneg_left (h.optional (p.step_valid a ha 1 (by decide)) _) q_pos.le))
    (mul_le_mul_of_nonneg_left (h.optional (p.step_valid a ha (-1) (by decide)) _)
      (inv_nonneg.mpr q_pos.le))

theorem testBound.active (h : testBound p B n) (ha : p.valid a) (x : ℤ) :
    ∑ y ∈ zone x, ∑ r ∈ words B n, amount B a (y :: r) x ≤
      ((7 + rate) * p.b a) * (B.card + rate)^n := by
  rw [zone_sum]
  have hr := rate_pos
  apply le_trans _ (mul_le_mul_of_nonneg_right (p.combine ha) (by positivity))
  rw [add_mul,Finset.sum_mul]
  apply add_le_add (h.center ha x)
  apply sum_le_sum
  intro i hi
  exact (sum_le_sum fun r _ => amount_off p ha hi).trans
    (h.optional (p.off_valid a ha i hi) x)

theorem testBound.inactive (h : testBound p B n) (ha : p.valid a) (hz : zone x ⊆ B) :
    ∑ y ∈ B \ zone x, ∑ r ∈ words B n, amount B a (y :: r) x ≤
      ((B.card : ℝ) - 7) * (p.b a * (B.card + rate)^n) := by
  have hcard := card_le_card hz
  rw [card_zone] at hcard
  calc
    _ ≤ ∑ _ ∈ B \ zone x, (p.b a : ℝ) * (B.card + rate)^n := by
      apply sum_le_sum
      intro y hy
      have he := not_in_zone (mem_sdiff.mp hy).2
      exact (sum_le_sum fun r _ => amount_far p ha he.1 he.2).trans (h a ha x)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hz,card_zone,Nat.cast_sub hcard]
      norm_num

theorem Bound.test (p : Bound) (B : Box) (n : ℕ) : testBound p B n := by
  have hr := rate_pos
  induction n with
  | zero =>
    intro a ha x
    have hp : (1 : ℝ) ≤ p.b a := by exact_mod_cast p.positive a ha
    simp only [words,sum_singleton,pow_zero,mul_one,amount,optimum_empty,sub_self,mul_zero,exp_zero]
    split <;> linarith
  | succ n ih =>
    intro a ha x
    by_cases hz : zone x ⊆ B
    · rw [words_sum_succ,← Finset.sum_sdiff hz]
      apply le_trans (add_le_add (ih.inactive ha hz) (ih.active ha x))
      rw [pow_succ]
      exact le_of_eq (by ring)
    have hn (r : History) : ¬ (Good a r x ∧ Fits B r x) :=
      fun h => hz ((zone_subset x).trans h.2.local_window)
    simp only [amount,ite_eq_right (hn _),sum_const_zero]
    positivity

end
end Tilt
end KPZ
