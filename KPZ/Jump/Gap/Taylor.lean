module

public import KPZ.Jump.Increment

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

def series (k : ℕ) (x : ℝ) := ∑ i ∈ Finset.range k, x^i / i.factorial

def approximation (k : ℕ) (x v : ℝ) := series k (x*v) * series k (-(x^2)/2)

def weight (x v : ℝ) := exp (x*v - x^2/2)

def envelope (k : ℕ) (v : ℝ) := (momentCost k + 1)*exp (2*|v|+1)

theorem envelope_nonneg (k : ℕ) (v : ℝ) : 0 ≤ envelope k v :=
  mul_nonneg (by linarith [momentCost_pos k]) (exp_pos _).le

theorem series_error (k : ℕ) (x : ℝ) :
    |exp x - series k x| ≤ |x|^k * exp |x| := by
  have he := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) k
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simpa only [series,Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_sum,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs]
    using he

theorem series_abs (k : ℕ) (x : ℝ) :
    |series k x| ≤ exp |x| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_div,abs_pow,Nat.abs_cast]
  exact Real.sum_le_exp_of_nonneg (abs_nonneg _) _

theorem series_scale (k : ℕ) (hy : |y| ≤ M) (hx : 1 ≤ |x|) :
    |series k (x*y)| ≤ |x|^k * exp M := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg ((abs_nonneg _).trans hy) k) (pow_nonneg (abs_nonneg x) _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_div,abs_pow,Nat.abs_cast,abs_mul,mul_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hx (Finset.mem_range.mp hi).le)
      (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity) (by positivity)) (by positivity)

private theorem small_error (k : ℕ) (hx : |x| ≤ 1) (v : ℝ) :
    |weight x v - approximation k x v| ≤ |x|^k * envelope k v := by
  let y := -(x^2)/2
  have hy : |y| ≤ |x| := by
    unfold y
    rw [abs_div,abs_neg,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [abs_nonneg x]
  have hu : |x*v| ≤ |v| := by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) hx
  have h₁ : |exp (x*v) - series k (x*v)| ≤ |x|^k * (momentCost k * exp (2*|v|)) := by
    apply (series_error _ _).trans
    rw [abs_mul,mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he := mul_le_mul (pow_exp k v) (exp_le_exp.mpr (show |x| * |v| ≤ |v| by
      rwa [← abs_mul])) (exp_pos _).le (mul_nonneg (momentCost_pos _).le (exp_pos _).le)
    rw [mul_assoc,← exp_add] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith [abs_nonneg v])) (momentCost_pos k).le)
  have h₂ : |exp y - series k y| ≤ |x|^k * exp 1 :=
    (series_error _ _).trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy _)
      (exp_le_exp.mpr (hy.trans hx)) (exp_pos _).le (by positivity))
  have h₃ := mul_le_mul h₁
    (show |exp y| ≤ exp 1 by rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (hy.trans hx)))
    (abs_nonneg _) (by have := momentCost_pos k; positivity)
  have h₄ := mul_le_mul ((series_abs k (x*v)).trans
      (exp_le_exp.mpr (show |x*v| ≤ 2*|v| by linarith [abs_nonneg v]))) h₂
    (abs_nonneg _) (exp_pos _).le
  rw [← abs_mul] at h₃ h₄
  rw [weight,sub_eq_add_neg (x*v),← neg_div,exp_add,approximation,
    show exp (x*v)*exp y - series k (x*v)*series k y =
      (exp (x*v)-series k (x*v))*exp y + series k (x*v)*(exp y-series k y) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h₃ h₄).trans_eq (by rw [envelope,exp_add];ring))

theorem approximation_error (k : ℕ) (x v : ℝ) :
    |weight x v - approximation k x v| ≤
      |x|^k * weight x v + (|x|^k+|x|^(3*k))*envelope k v := by
  have he := envelope_nonneg k v
  rcases le_total |x| 1 with hx|hx
  · apply (small_error k hx v).trans
    rw [add_mul]
    exact le_add_of_nonneg_of_le (by unfold weight;positivity) (le_add_of_nonneg_right (by positivity))
  have hv := series_scale k (le_refl |v|) hx
  have hy := series_scale k (by norm_num : |-(1:ℝ)/2| ≤ 1)
    (show 1 ≤ |x^2| by rw [abs_pow];exact one_le_pow₀ hx)
  rw [abs_pow,← pow_mul,show x^2 * (-1/2) = -(x^2)/2 by ring] at hy
  rw [approximation]
  apply (abs_sub _ _).trans
  rw [abs_of_pos (show 0 < weight x v from exp_pos _),abs_mul]
  apply add_le_add (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ hx))
  apply (mul_le_mul hv hy (abs_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm,← exp_add,← pow_add,show k+2*k=3*k by omega]
  exact mul_le_mul (le_add_of_nonneg_left (by positivity))
    ((exp_le_exp.mpr (show |v|+1 ≤ 2*|v|+1 by linarith [abs_nonneg v])).trans
      (le_mul_of_one_le_left (exp_pos _).le (by linarith [momentCost_pos k])))
    (exp_pos _).le (by positivity)

end
end KPZ.Jump
