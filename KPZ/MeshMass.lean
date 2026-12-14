module

public import KPZ.MeshRecurrence

@[expose] public section

namespace KPZ.Penalty

open Real Filter Topology
noncomputable section

variable {c ε z p P : ℝ} {Λ : ℕ}

private theorem decay_sum (hc : 0 < c) :
    ∑' a, decayWeight c a ≤ 2 * (1 + c⁻¹)^2 := by
  let r := exp (-c)
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hs := summable_geometric_of_lt_one hr.le hr'
  have hn (k : ℕ) : exp (-(c*k)) = r^k := by
    rw [show -(c*k) = (k:ℝ)*(-c) by ring,exp_nat_mul]
  let f := fun x : ℤ => exp (-(c*|(x:ℝ)|))
  have hf (k : ℕ) : f k = r^k := by simpa [f] using hn k
  have hg (k : ℕ) : f (-(k+1)) = r^k*r := by
    simpa only [f,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,abs_neg,
      abs_of_nonneg (show 0 ≤ (k:ℝ)+1 by positivity),Nat.cast_add,Nat.cast_one,pow_succ] using hn (k+1)
  have he : ∑' x : ℤ, f x = (1-r)⁻¹ + (1-r)⁻¹*r := by
    rw [tsum_of_nat_of_neg_add_one (f := f) (by simp only [hf]; exact hs)
      (by simp only [hg]; exact hs.mul_right r)]
    simp only [hf,hg,tsum_mul_right,tsum_geometric_of_lt_one hr.le hr']
  have h₁ : (1-r)⁻¹ ≤ 1 + c⁻¹ := by
    have hb : r*(c+1) ≤ 1 := by
      unfold r
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
      exact add_one_le_exp _
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hr')]
    field_simp
    linarith
  have h₂ : (1-r)⁻¹ * r ≤ 1+c⁻¹ :=
    (mul_le_of_le_one_right (by have := sub_pos.mpr hr'; positivity) hr'.le).trans h₁
  rw [(decayWeight_summable hc).tsum_prod]
  change ∑' x : ℤ, ∑' k : ℕ, f x * exp (-(c*k)) ≤ _
  simp only [hn,tsum_mul_left,tsum_geometric_of_lt_one hr.le hr',tsum_mul_right,he]
  apply le_trans (mul_le_mul (add_le_add h₁ h₂) h₁
    (inv_nonneg.mpr (sub_nonneg.mpr hr'.le)) (by positivity))
  exact le_of_eq (by ring)

theorem mass_bound (he : 0 < ε) : mass ε ≤ 2*(1+(1+speed)/ε)^2 := by
  have := speed_pos
  apply (decay_sum (by positivity : 0 < ε * (1+speed)⁻¹)).trans
  rw [mul_inv_rev,inv_inv,div_eq_mul_inv]

theorem penalty_small (h : (1:ℝ) ≤ Λ) (hC : 4*(2+speed)^2 ≤ (Λ:ℝ))
    (hp : |p| ≤ (Λ:ℝ)/2) (hz : z = 100*log Λ/Λ) (hb : (Λ:ℝ)⁻¹ ≤ z) :
    mass (z^2) * penaltyFactor Λ p z ≤ z^2 * (tau Λ:ℝ) := by
  have hΛ : 0 < (Λ:ℝ) := by linarith
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hb
  have h₁ : mass (z^2) ≤ 2*((2+speed)*Λ^2)^2 := by
    apply (mass_bound (by positivity : 0 < z^2)).trans
    have hs := speed_pos
    have hi : (z^2)⁻¹ ≤ (Λ:ℝ)^2 := by
      have h' := pow_le_pow_left₀ (by positivity) hb 2
      rw [inv_pow] at h'
      exact (inv_le_comm₀ (by positivity) (by positivity)).mpr h'
    rw [div_eq_mul_inv]
    gcongr
    have h₂ := mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 1+speed)
    linarith [one_le_pow₀ h (n := 2)]
  have h₂ : exp (z * (|p| - Λ)) ≤ ((Λ:ℝ)^50)⁻¹ := by
    have e : exp (-(50*log Λ)) = ((Λ:ℝ)^50)⁻¹ := by
      rw [exp_neg,show (50:ℝ) = ((50:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hΛ]
    rw [← e,exp_le_exp]
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hp (Λ:ℝ)) hz'.le)
    rw [hz]
    exact le_of_eq (by field_simp; ring)
  have h₃ : (1:ℝ) / Λ^12 ≤ z^2 * (tau Λ:ℝ) := by
    rw [tau_real]
    apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2)
      (by positivity))
    exact le_of_eq (by field_simp)
  apply le_trans _ h₃
  unfold penaltyFactor
  apply le_trans (mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    (by positivity) (by positivity))
  have h₄ : 4*(2+speed)^2 ≤ (Λ:ℝ)^34 :=
    hC.trans (le_self_pow₀ h (by norm_num))
  field_simp
  linarith

end
end KPZ.Penalty
