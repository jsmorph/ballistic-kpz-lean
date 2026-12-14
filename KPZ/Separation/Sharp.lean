module

public import KPZ.Separation.Scales

@[expose] public section

namespace KPZ.Separation

open Real Filter Topology Road
noncomputable section

def Improvement (s : ℝ) (M : ℕ) (K : ℝ) (Λ : ℕ) : Prop :=
  ∀ n : ℕ, ∀ x β : ℝ, Admissible M n x → K ≤ n*x →
    price Λ s n x ≤ β → n*Penalty.deficit Λ x ≤ β/K →
    K*β ≤ n*Penalty.deficit Λ ((1+1/K)*x) →
    ∃ l : ℕ, 2 ≤ l ∧ (l:ℝ) ≤ K ∧ price Λ s (l*n) x ≤ β/4

def Rewidth (a : PriceScales) (Λ : ℕ) : Prop :=
  ∀ n : ℕ, ∀ x y : ℝ, Admissible a.M n x → Admissible a.M (a.L*n) y →
    a.H/2 ≤ n*x → (x/2 ≤ y ∧ y ≤ (1-a.δ/100)*x ∨ y = x) →
    price Λ a.s (a.L*n) y ≤ a.C * price Λ a.s n x

variable {a : PriceScales} {Λ n i m t : ℕ} {x : ℝ} {w : ℕ → ℝ}

theorem admissible_dvd (hx : Admissible a.M n x) (h : n ∣ m) (hm : 0 < m) :
    Admissible a.M m x := by
  obtain ⟨k,rfl⟩ := h
  rw [mul_comm] at hm ⊢
  exact hx.mul (Nat.pos_of_mul_pos_right hm)

theorem Eligible.sharp_prices (h : Eligible a Λ w i n x) (hw : Widths Λ a.f w)
    (hs : Sharp a.δ w i) :
    Penalty.deficit Λ x ≤ level a.f (i+2) ∧
      a.K * a.rate i ≤ Penalty.deficit Λ ((1+1/a.K)*x) := by
  obtain ⟨hl,hu⟩ := h.band.sharp hw a.spacing hs
  rw [a.expand] at hu
  have hx := h.admissible
  have he : (1+1/a.K)*x ≤ 1 := (mul_le_mul_of_nonneg_left hx.upper
    (by have := a.K_pos; positivity)).trans a.expand_small
  constructor
  · exact (deficit_mono hw.penalty hx.positive.le hl (hw.le_one _)).trans_eq (hw.value _)
  exact (a.rate_large i).trans ((hw.value i).symm.le.trans
    (deficit_mono hw.penalty (hw.pos _).le hu he))

theorem Eligible.iteration (h : Eligible a Λ w i n x) (hw : Widths Λ a.f w)
    (hs : Sharp a.δ w i) (himp : Improvement a.s a.M a.K Λ) :
    ∃ t m : ℕ, n ≤ m ∧ n ∣ m ∧ (m:ℝ) ≤ a.K^t*n ∧
      price Λ a.s m x ≤ (a.K * level a.f (i+2))*m ∧
      a.rate i*n/4^t ≤ (a.K * level a.f (i+2))*m ∧
      (a.K * level a.f (i+2))*m ≤ 4*a.K*(a.rate i*n/4^t) := by
  have hp := a.K_pos
  have hl := level_pos a.factor (i+1)
  have ht : a.K * level a.f (i+2) ≤ a.rate i := by
    rw [level_succ a.f (i+1),PriceScales.rate]
    exact mul_le_mul (a.ratio_lower) (mul_le_of_le_one_left hl.le a.small.le)
      (mul_nonneg a.factor.le hl.le) a.ratio_pos.le
  refine iterate_drop (p := fun m => price Λ a.s m x) (by linarith [a.large])
    h.admissible.length (mul_pos hp (level_pos a.factor _)) ht h.bound ?_
  intro m hm hmn b hb he hg
  have h₀ := admissible_dvd h.admissible hmn (h.admissible.length.trans_le hm)
  have hu := (h.size hw).trans (mul_le_mul_of_nonneg_right
    (show (n:ℝ) ≤ m by exact_mod_cast hm) h.admissible.positive.le)
  obtain ⟨hd,hD⟩ := h.sharp_prices hw hs
  apply himp m x b h₀ (a.size.trans hu) hg
  · rw [le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ (m:ℝ)*a.K)]
  linarith [mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) m)]


theorem sufficient_rounds (hn : 0 < n) (hm : (m:ℝ) ≤ a.K^t*n)
    (he : a.rate i*n/4^t ≤ (a.K * level a.f (i+2))*m) :
    a.m ≤ t := by
  have hp := a.K_pos
  have hf := a.factor
  have hl := level_pos hf (i+1)
  have hh : a.K * level a.f (i+2) ≤ a.f * a.rate i := by
    rw [level_succ a.f (i+1),PriceScales.rate]
    linarith [mul_le_mul_of_nonneg_right a.ratio_lower (mul_pos hf hl).le]
  have hr := a.rate_pos i
  have hb := he.trans (mul_le_mul hh hm (by positivity) (by positivity))
  rw [div_le_iff₀ (by positivity)] at hb
  by_contra! h
  have h₁ := pow_le_pow_right₀ (show 1 ≤ 4*a.K by linarith [a.large]) h.le
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hf.le).trans_lt a.rounds
  rw [mul_pow] at h₂
  linarith [mul_lt_mul_of_pos_right h₂ (mul_pos hr (Nat.cast_pos.mpr hn))]

theorem Eligible.resize (h : Eligible a Λ w i n x) (hw : Widths Λ a.f w)
    (hs : Sharp a.δ w i) (hr : Rewidth a Λ) (hm : n ≤ m) (hd : n ∣ m)
    (hp : price Λ a.s m x ≤ (a.K * level a.f (i+2))*m) :
    ∃ y, Eligible a Λ w (i+1) (a.L*m) y := by
  have hn := h.admissible.length
  have hm' := hn.trans_le hm
  have hL := a.L_pos
  have ha := admissible_dvd h.admissible hd hm'
  have hy : a.H/2 ≤ m*x := (h.size hw).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ha.positive.le)
  have hh : a.H ≤ (↑(a.L*m):ℝ)*w (i+2) := by
    have hxy := h.band.sharp hw a.spacing hs
    have hl : (2:ℝ) ≤ a.L := by exact_mod_cast a.multiplier
    rw [Nat.cast_mul,mul_assoc]
    linarith [mul_le_mul_of_nonneg_right hl
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (hw.pos (i+2)).le),
      mul_le_mul_of_nonneg_left hxy.1 (Nat.cast_nonneg (α := ℝ) m)]
  have hf : 10*a.M ≤ a.δ*w (i+2)*(↑(a.L*m):ℝ) := by
    rw [mul_assoc,mul_comm (w _)]
    exact a.fine.trans (mul_le_mul_of_nonneg_left hh a.spacing.pos.le)
  obtain ⟨y,had,hb,hg⟩ := h.band.transfer hw a.spacing hs a.params.mesh
    (Nat.mul_pos hL hm') (dvd_mul_of_dvd_right ha.time _) hf (ha.mul hL)
  refine ⟨y,had,hb,hh,?_⟩
  apply (hr m x y ha had hy hg).trans
  apply (mul_le_mul_of_nonneg_left hp a.C_pos.le).trans
  rw [a.rate_scale (i+1),Nat.cast_mul]
  have := a.C_pos
  exact le_of_eq (by field_simp)


theorem LeastPrices.drop {N : ℕ → ℕ} {X : ℕ → ℝ}
    (h : LeastPrices a Λ w N X) (himp : Improvement a.s a.M a.K Λ) (hr : Rewidth a Λ)
    (i : ℕ) (hs : Sharp a.δ w i) :
    budget a N (i+1) ≤ budget a N i / 2 := by
  have hi := h.valid i
  obtain ⟨t,m,hm,hd,hg,hp,hl,hu⟩ := hi.iteration h.toWidths hs himp
  have ht := sufficient_rounds hi.admissible.length hg hl
  obtain ⟨y,hy⟩ := hi.resize h.toWidths hs hr hm hd hp
  have hb : budget a N (i+1) ≤ a.C*((a.K*level a.f (i+2))*m) := by
    rw [a.rate_scale (i+1)]
    have := a.C_pos
    unfold budget
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.least _ _ _ hy))
      (a.rate_pos _).le).trans
    rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)
  have hh := a.discount.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ht)
  apply (hb.trans (mul_le_mul_of_nonneg_left hu a.C_pos.le)).trans
  unfold budget
  have := a.rate_pos i
  field_simp
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) (N i))]

end
end KPZ.Separation
