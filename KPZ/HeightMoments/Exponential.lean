module

public import KPZ.HeightMoments.Product

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Barrier Real

variable {n : ℕ} {z C : ℝ}

private theorem exp_linear (x : ℝ) (hz : 0 ≤ z) :
    exp (z*x) ≤ 1 + z*(x^2+exp (2*z*x)) := by
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-(z*x))) (exp_pos (z*x)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h₁
  have h₂ : x*exp (z*x) ≤ x^2+exp (2*z*x) := by
    rw [mul_assoc,two_mul,exp_add]
    nlinarith only [sq_nonneg (x-exp (z*x)),sq_nonneg x,sq_nonneg (exp (z*x))]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hz]

theorem integerMGF_step (n : ℕ) (hz : 0 ≤ z)
    (h : (∫ ω, scaled ω ^ 2 ∂grid 1 n) ≤ C) :
    integerMGF n (z/beta n) ≤ 1+z*(C+integerMGF n (2*z/beta n)) := by
  have hb := beta_pos n
  have hi := exp_integrable n (show 0 ≤ 2*z/beta n by positivity)
  have he : integerMGF n (z/beta n) ≤
      ∫ ω, 1+z*(scaled ω^2+exp (2*z/beta n*integerCost ω)) ∂grid 1 n := by
    apply integral_mono (exp_integrable n (by positivity)) ((integrable_const _).add
      (((scaled_square_integrable n).add hi).const_mul _))
    intro ω
    simp only [Pi.add_apply,div_mul_eq_mul_div]
    simpa only [scaled,div_mul_eq_mul_div,mul_div_assoc] using exp_linear (scaled ω) hz
  rw [integral_add (g := fun ω => z*(scaled ω^2+exp (2*z/beta n*integerCost ω))) (integrable_const _) (((scaled_square_integrable n).add hi).const_mul _),
    integral_const_mul,integral_add (scaled_square_integrable n) hi,integral_const,probReal_univ,
    one_smul] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) hz))

theorem split_count (hg : BetaGrowth) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ n : ℕ, 0 < n/k → 2*beta (n/k:ℕ) ≤ beta n := by
  obtain ⟨c,η,hc,hη,h⟩ := hg
  have he := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 2).and (he.eventually_ge_atTop (2/c))).exists
  refine ⟨k,hk,fun n hn => ?_⟩
  have ht : 1 ≤ ((n/k:ℕ):ℝ≥0) := by exact_mod_cast hn
  have ht' : ((n/k:ℕ):ℝ≥0) ≤ n := Nat.cast_le.mpr (Nat.div_le_self n k)
  rw [← le_div_iff₀ (beta_pos _)]
  apply le_trans _ (h _ _ ht ht')
  have h₁ : (k:ℝ) ≤ (n:ℝ)/(↑(n/k:ℕ):ℝ≥0) := by
    rw [NNReal.coe_natCast,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.mul_div_le n k
  rw [← div_le_iff₀' hc,NNReal.coe_natCast]
  exact (show 2/c ≤ (k:ℝ)^η from hk').trans (rpow_le_rpow (by positivity) h₁ hη.le)

theorem integer_exponential :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1/2 ∧ ∀ n : ℕ, integerMGF n (z/beta n) ≤ 2 := by
  obtain ⟨C,hC,h⟩ := scaled_square
  obtain ⟨k,hk,hs⟩ := split_count beta_growth
  let B := exp (speed*k)*2^k
  have hb : 0 < C+B := by unfold B;positivity
  let z := min (1/2:ℝ) (1/(C+B))
  have hz : 0 < z := by unfold z;positivity
  have hz' : 2*z ≤ 1 := by linarith only [show z ≤ 1/2 from min_le_left _ _]
  have hB : z*(C+B) ≤ 1 := (le_div_iff₀ hb).mp (min_le_right _ _)
  refine ⟨z,hz,min_le_left _ _,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := beta_pos n
    have he : integerMGF n (2*z/beta n) ≤ B := by
      refine integerMGF_split hk (by positivity) ((div_le_one hn).mpr (hz'.trans (beta_one_le n))) ?_
      rcases Nat.eq_zero_or_pos (n/k) with hh|hh
      · rw [hh]
        exact (integerMGF_le 0 (by positivity)).trans (by simp)
      refine (integerMGF_mono _ (by positivity) ?_).trans
        (ih _ (Nat.div_lt_self (hh.trans_le (Nat.div_le_self n k)) hk))
      rw [div_le_div_iff₀ hn (beta_pos _)]
      linarith only [mul_le_mul_of_nonneg_left (hs n hh) hz.le]
    exact (integerMGF_step n hz.le (h n)).trans
      (by linarith only [hB,mul_le_mul_of_nonneg_left he hz.le])

end
end KPZ.HeightMoments
