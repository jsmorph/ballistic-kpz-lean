module

public import KPZ.SharpMean.Step
public import KPZ.Gain.Theorem

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

def time (t : ℝ≥0) (j : ℕ) := (2:ℝ≥0)^j * t

def site (x : ℤ) (j : ℕ) := (2:ℤ)^j * x

theorem time_ge (t : ℝ≥0) (j : ℕ) : t ≤ time t j :=
  le_mul_of_one_le_left zero_le (one_le_pow₀ (by norm_num))

theorem time_succ (t : ℝ≥0) (j : ℕ) : time t (j+1) = time t j + time t j := by
  rw [time,time,pow_succ',mul_assoc,two_mul]

theorem site_succ (x : ℤ) (j : ℕ) : site x (j+1) = 2*site x j := by
  rw [site,site,pow_succ',mul_assoc]

theorem inside (hx : |(x:ℝ)| ≤ a*t) (j : ℕ) :
    |(site x j:ℝ)| ≤ a*time t j := by
  simp only [site,time,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,abs_mul,abs_pow,
    abs_of_pos (by norm_num : (0:ℝ) < 2),NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat]
  rw [mul_left_comm a]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem size_time (ht : 0 < t) (hs : 0 ≤ shapeCost t 0 x) (j : ℕ) :
    size (time t j) (site x j) ≤ (2:ℝ)^j * size t x := by
  unfold size
  rw [time,site,shape_scaled,mul_add,mul_one,← mul_div_assoc]
  exact add_le_add (one_le_pow₀ (by norm_num)) (div_le_div_of_nonneg_left
    (mul_nonneg (by positivity) hs) (beta_pos t) (beta_mono ht (time_ge t j)))

private theorem beta_time :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ j : ℕ,
      beta (time t j) ≤ A*((2:ℝ)^j)^(1/2:ℝ)*beta t := by
  obtain ⟨A,a,hA,ha,h⟩ := beta_upper_growth
  refine ⟨A,hA,fun t ht j => ?_⟩
  have ht' := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  rw [← div_le_iff₀ (beta_pos t)]
  apply (h _ _ ht (time_ge t j)).trans
  rw [time,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat,mul_div_cancel_right₀ _ ht'.ne']
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
    (one_le_pow₀ (by norm_num)) (sub_le_self _ ha.le)) hA.le

theorem decay (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r < 1 ∧
      ∀ t : ℝ≥0, 1 ≤ t → ∀ x : ℤ, 0 ≤ shapeCost t 0 x → ∀ j : ℕ,
        error (time t j) (site x j) ξ ≤ (2:ℝ)^j*A*r^j*error t x ξ := by
  obtain ⟨A,hA,h⟩ := beta_time
  let r := (2:ℝ)^(ξ-1/2)
  have hr : r < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hξ')
  refine ⟨A,r,hA,by unfold r; positivity,hr,?_⟩
  intro t ht x hs j
  have ht' := zero_lt_one.trans_le ht
  have hs' : 0 ≤ shapeCost (time t j) 0 (site x j) := by
    rw [time,site,shape_scaled]
    positivity
  have h₁ := size_time ht' hs j
  apply (mul_le_mul (h _ ht j)
    (rpow_le_rpow (zero_le_one.trans (size_one hs')) h₁ hξ.le)
    (rpow_nonneg (zero_le_one.trans (size_one hs')) _) ((beta_pos _).le.trans (h _ ht j))).trans
  have he : ((2:ℝ)^j)^(1/2:ℝ)*((2:ℝ)^j)^ξ = (2:ℝ)^j*r^j := by
    rw [← rpow_add (by positivity),show 1/2+ξ = 1+(ξ-1/2) by ring,
      rpow_add (by positivity),rpow_one,← rpow_natCast_mul (by norm_num),mul_comm (j:ℝ),
      rpow_mul_natCast (by norm_num)]
  rw [mul_rpow (by positivity) (zero_le_one.trans (size_one hs))]
  unfold error
  exact le_of_eq (by rw [← mul_assoc, mul_right_comm _ A, ← he]; ring)

end
end KPZ.SharpMean
