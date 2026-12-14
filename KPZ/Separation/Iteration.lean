module

public import KPZ.Separation.Band

@[expose] public section

namespace KPZ.Separation

open Real Filter Topology
noncomputable section

variable {n : ℕ} {K θ r β : ℝ} {p : ℕ → ℝ}

/-- Repeat the sharp comparison until the price per unit length is at most θ. -/
theorem iterate_drop (hK : 1 ≤ K) (hn : 0 < n) (hθ : 0 < θ)
    (hr : θ ≤ r) (hp : p n ≤ r*n)
    (step : ∀ m : ℕ, n ≤ m → n ∣ m → ∀ b : ℝ, θ*m < b → b ≤ r*m → p m ≤ b →
      ∃ l : ℕ, 2 ≤ l ∧ (l:ℝ) ≤ K ∧ p (l*m) ≤ b/4) :
    ∃ (t m : ℕ), n ≤ m ∧ n ∣ m ∧ (m:ℝ) ≤ K^t*n ∧ p m ≤ θ*m ∧ r*n/4^t ≤ θ*m ∧
      θ*m ≤ 4*K*(r*n/4^t) := by
  have hr' := hθ.trans_le hr
  have hn' : 0 < (n:ℝ) := by positivity
  have hK' := zero_lt_one.trans_le hK
  have hrec (j t m : ℕ) (hm : n ≤ m) (hmn : n ∣ m) (hg : (m:ℝ) ≤ K^t*n)
      (h₁ : p m ≤ r*n/4^t) (h₂ : θ*m ≤ 4*K*(r*n/4^t))
      (h₃ : r*n/4^t ≤ 4^j*(θ*m)) :
      ∃ (t m : ℕ), n ≤ m ∧ n ∣ m ∧ (m:ℝ) ≤ K^t*n ∧ p m ≤ θ*m ∧ r*n/4^t ≤ θ*m ∧
        θ*m ≤ 4*K*(r*n/4^t) := by
    induction j generalizing t m with
    | zero =>
      rw [pow_zero,one_mul] at h₃
      exact ⟨t,m,hm,hmn,hg,h₁.trans h₃,h₃,h₂⟩
    | succ j ih =>
      rcases le_or_gt (r*n/4^t) (θ*m) with h|h
      · exact ⟨t,m,hm,hmn,hg,h₁.trans h,h,h₂⟩
      have hu : r*n/4^t ≤ r*m :=
        (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hr'.le)
      obtain ⟨l,hl,hlK,hlp⟩ := step m hm hmn _ h hu h₁
      have hm' : m ≤ l*m := Nat.le_mul_of_pos_left m (by omega)
      have eq : r*n/4^(t+1) = (r*n/4^t)/4 := by rw [div_div,pow_succ]
      refine ih (t+1) (l*m) (hm.trans hm') (dvd_mul_of_dvd_right hmn l) ?_ (eq.symm ▸ hlp) ?_ ?_
      · rw [Nat.cast_mul,pow_succ',mul_assoc]
        exact mul_le_mul hlK hg (by positivity) hK'.le
      · rw [eq,Nat.cast_mul]
        have hv := mul_le_mul_of_nonneg_right hlK (by positivity : 0 ≤ θ*m)
        linarith [mul_le_mul_of_nonneg_left h.le hK'.le]
      · rw [eq,div_le_iff₀ (by norm_num)]
        rw [pow_succ] at h₃
        have hv := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ ↑(l*m) by exact_mod_cast hm') hθ.le)
          (by positivity : 0 ≤ (4:ℝ)^j)
        linarith
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (r/θ) (show (1:ℝ) < 4 by norm_num)
  apply hrec j 0 n le_rfl (dvd_refl n) (by simp) (by simpa)
  · simp only [pow_zero,div_one]
    have h₀ := mul_le_mul_of_nonneg_right hr hn'.le
    exact h₀.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  simp only [pow_zero,div_one]
  exact (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hθ).mp hj).le hn'.le).trans_eq
    (mul_assoc _ _ _)

end
end KPZ.Separation
