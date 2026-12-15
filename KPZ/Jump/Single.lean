module

public import KPZ.Jump.Subdivision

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

def singleCost (K : ℝ) := 3 * stepCost K * exp 1

theorem singleCost_pos (hK : 1 ≤ K) : 0 < singleCost K := by
  have hc := stepCost_pos hK
  unfold singleCost
  positivity

theorem Uniform.left (h : Uniform σ ν τ d δ K) (hd : δ ≤ 1)
    (ha : b-a = d) (hp : |p| ≤ 1) :
    |leftJump σ ν τ a b p - exp (-phase τ p)| ≤ singleCost K * √δ := by
  have hi := subdivide (fun p => leftJump σ ν τ a b p * exp (phase τ p))
    (fun _ _ hp hq => h.step hd ha hp hq) (stepCost_pos h.factor).le h.error hd hp
  have h₀ : phase τ 0 = 0 := by simp [phase]
  rw [left_zero,h₀,exp_zero,one_mul] at hi
  have hh := mul_le_mul hi (phase_exp h.time hp).2 (exp_pos _).le ((abs_nonneg _).trans hi)
  rw [← abs_of_pos (exp_pos (-phase τ p)),← abs_mul,sub_mul,one_mul,mul_assoc _ (exp _),
    ← exp_add,add_neg_cancel,exp_zero,mul_one] at hh
  exact hh.trans_eq (by unfold singleCost;ring)

theorem Uniform.right (h : Uniform σ ν τ d δ K) (hd : δ ≤ 1)
    (hb : c-b = d) (hq : |q| ≤ 1) :
    |rightJump σ ν τ b c q - exp (phase τ q)| ≤
      ((cycleCost + singleCost K*exp 1)*exp 1)*√δ := by
  have ha : b-(b-d) = d := by ring
  have he := h.cycle hd ha hb hq hq
  rw [diagonal,mul_one] at he
  have h₁ := h.left hd ha hq
  have hh := right_bound σ ν τ b c hq
  have h₂ := mul_le_mul h₁ ((abs_of_pos ((exp_pos _).trans_le hh.1)).le.trans hh.2)
    (abs_nonneg _) ((abs_nonneg _).trans h₁)
  rw [← abs_mul,sub_mul,abs_sub_comm] at h₂
  have hi := (abs_sub_le _ _ _).trans (add_le_add h₂ he)
  have ht := mul_le_mul hi (phase_exp h.time hq).1
    (exp_pos _).le ((abs_nonneg _).trans hi)
  rw [← abs_of_pos (exp_pos (phase τ q)),← abs_mul,sub_mul,one_mul,mul_right_comm,
    ← exp_add,neg_add_cancel,exp_zero,one_mul] at ht
  have hd' : δ ≤ √δ := by
    exact le_sqrt_of_sq_le (pow_le_of_le_one h.error.le hd (by decide : 2 ≠ 0))
  refine ht.trans ?_
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd' cycleCost_pos.le) (exp_pos 1).le]

def jumpCost (K : ℝ) := (2*exp 1*cycleCost + (1+exp 1*exp 1)*singleCost K)*exp 1

theorem jumpCost_pos (hK : 1 ≤ K) : 0 < jumpCost K := by
  have hc := cycleCost_pos
  have hd := singleCost_pos hK
  unfold jumpCost
  positivity

/-- The single-jump formula with a bounded exponential, uniform over both
slopes in [-1,1]. The localization probability is at most δ². -/
theorem Uniform.jump (h : Uniform σ ν τ d δ K) (hd : δ ≤ 1)
    (ha : b-a = d) (hb : c-b = d) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |middleJump σ ν τ a b c p q - exp (phase τ p - phase τ q)| ≤ jumpCost K * √δ := by
  have hr := h.ratio hd ha hb hp hq
  have h₁ := h.left hd ha hp
  have h₂ := h.left hd ha hq
  have hd' : δ ≤ √δ := by
    exact le_sqrt_of_sq_le (pow_le_of_le_one h.error.le hd (by decide : 2 ≠ 0))
  have hx := hr.trans (mul_le_mul_of_nonneg_left hd'
    (by have := cycleCost_pos;positivity))
  have hm := (abs_sub_le _ _ _).trans (add_le_add hx h₂)
  have hs : exp (phase τ p - phase τ q) ≤ exp 1 * exp 1 := by
    rw [sub_eq_add_neg,Real.exp_add]
    exact mul_le_mul (phase_exp h.time hp).1 (phase_exp h.time hq).2 (exp_pos _).le (exp_pos _).le
  have hn := mul_le_mul h₁ hs (exp_pos _).le ((abs_nonneg _).trans h₁)
  rw [← abs_of_pos (exp_pos (phase τ p-phase τ q)),← abs_mul,sub_mul,
    ← exp_add,show -phase τ p + (phase τ p-phase τ q) = -phase τ q by ring,abs_sub_comm] at hn
  have hi := (abs_sub_le _ _ _).trans (add_le_add hm hn)
  have hl := (left_bound σ ν τ a b hp).1
  rw [← mul_sub,abs_mul,abs_of_pos ((exp_pos _).trans_le hl)] at hi
  have hh := (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hi
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hh
  exact hh.trans_eq (by unfold jumpCost;ring)

end
end KPZ.Jump
