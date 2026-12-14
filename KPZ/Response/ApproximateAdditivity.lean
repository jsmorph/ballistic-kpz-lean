module

public import KPZ.Doubling

@[expose] public section

namespace KPZ

open Filter Topology Real
noncomputable section

namespace Response

/-- An additive error smaller than linear by a fixed power gives the
same rate of convergence of the slopes. -/
theorem approximate_additivity {f : ℕ → ℝ} {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (h : ∀ a b : ℕ, |f (a+b) - f a - f b| ≤
      C * (a+b:ℕ) * ((a+b:ℕ):ℝ)^(-δ)) :
    ∃ L A : ℝ, 0 < A ∧ ∀ m : ℕ, |f m - L*m| ≤ A*m*(m:ℝ)^(-δ) := by
  let q := (2:ℝ)^(-δ)
  have hq : q < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ)
  have hq' : 0 < q := by unfold q; positivity
  let g := fun m k : ℕ => f (m*2^k)/(2:ℝ)^k
  have ha (a b k : ℕ) : |g (a+b) k - g a k - g b k| ≤
      C * (a+b:ℕ) * ((a+b:ℕ):ℝ)^(-δ) * q^k := by
    unfold g
    rw [← sub_div,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k),add_mul]
    apply (div_le_div_of_nonneg_right (h _ _) (by positivity)).trans_eq
    rw [← add_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.mul_rpow (by positivity)
      (by positivity),← Real.rpow_natCast_mul (by norm_num),mul_comm (k:ℝ),
      Real.rpow_mul_natCast (by norm_num)]
    unfold q
    field_simp
  have hd (m k : ℕ) :
      dist (g m k) (g m (k+1)) ≤ C*q*m*(m:ℝ)^(-δ) * q^k := by
    have he : g m (k+1) = g (m+m) k/2 := by
      unfold g
      rw [show m*2^(k+1) = (m+m)*2^k by ring,pow_succ,div_div]
    rw [Real.dist_eq,he,show g m k - g (m+m) k/2 = -(g (m+m) k - g m k - g m k)/2
      by ring,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (div_le_div_of_nonneg_right (ha m m k) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    rw [Nat.cast_add,← two_mul,Real.mul_rpow (by norm_num) (by positivity)]
    unfold q
    ring
  choose L hL using fun m => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric q _ hq (hd m))
  have hsum (a b : ℕ) : L (a+b) = L a + L b := by
    have ht := (((hL (a+b)).sub (hL a)).sub (hL b)).abs
    have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one hq'.le hq).const_mul
      (C * (a+b:ℕ) * ((a+b:ℕ):ℝ)^(-δ))
    have he := le_of_tendsto_of_tendsto ht hu (Eventually.of_forall (ha a b))
    rw [mul_zero,abs_nonpos_iff] at he
    linarith
  have hlin (m : ℕ) : L m = L 1*m := by
    induction m with
    | zero => simpa using (show L 0 = 0 by linarith [hsum 0 0])
    | succ m ih => rw [hsum,ih,Nat.cast_succ]; ring
  refine ⟨L 1,C*q/(1-q),div_pos (by positivity) (sub_pos.mpr hq),?_⟩
  intro m
  have hh := dist_le_of_le_geometric_of_tendsto q _ hq (hd m) (hL m) 0
  rw [Real.dist_eq,hlin] at hh
  simpa only [g,pow_zero,mul_one,div_one,div_mul_eq_mul_div] using hh

end Response

end
end KPZ
