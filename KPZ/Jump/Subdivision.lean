module

public import KPZ.Jump.Step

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

def stepCost (K : ℝ) := exp 1 * (2*exp 1*cycleCost + exp 1*(2 + (exp 1 + (1+K) + 4)))

theorem stepCost_pos (hK : 1 ≤ K) : 0 < stepCost K := by
  have hc := cycleCost_pos
  have hk := zero_lt_one.trans_le hK
  unfold stepCost
  positivity

theorem phase_exp (ht : τ.val ≤ 1) (hp : |p| ≤ 1) :
    exp (phase τ p) ≤ exp 1 ∧ exp (-phase τ p) ≤ exp 1 := by
  have h := abs_le.mp (phase_small ht hp)
  exact ⟨exp_le_exp.mpr h.2,exp_le_exp.mpr (neg_le.mpr h.1)⟩

theorem Uniform.step (h : Uniform σ ν τ d δ K) (hd : δ ≤ 1)
    (ha : b-a = d) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |leftJump σ ν τ a b p * exp (phase τ p) - leftJump σ ν τ a b q * exp (phase τ q)| ≤
      stepCost K * ((p-q)^2 + δ) := by
  have hb : b+d-b = d := by ring
  have hr := h.ratio hd ha hb hp hq
  have hi := h.first_order ha hb hp hq
  have hz := left_bound σ ν τ a b hp
  have hz' : |leftJump σ ν τ a b p| ≤ exp 1 :=
    (abs_of_pos ((exp_pos _).trans_le hz.1)).le.trans hz.2
  have hh := mul_le_mul hz' hi (abs_nonneg _) (exp_pos _).le
  rw [← abs_mul,mul_sub,abs_sub_comm] at hh
  have hc := (abs_sub_le _ _ _).trans (add_le_add hh hr)
  have hm := mul_le_mul hc (phase_exp h.time hq).1 (exp_pos _).le ((abs_nonneg _).trans hc)
  rw [← abs_of_pos (exp_pos (phase τ q)),← abs_mul,sub_mul,mul_assoc _ (exp _),
    ← exp_add,sub_add_cancel] at hm
  apply hm.trans
  have hl := cycleCost_pos
  have hk := zero_lt_one.trans_le h.factor
  have he := h.error
  unfold stepCost
  rw [mul_comm _ (exp 1),mul_assoc (exp 1) _ ((p-q)^2+δ)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hx := mul_nonneg (mul_pos (exp_pos 1) hl).le (sq_nonneg (p-q))
  have hy := mul_nonneg (show 0 ≤ exp 1 * (exp 1 + (1+K) + 4) by positivity) (sq_nonneg (p-q))
  have ht := mul_nonneg (exp_pos 1).le he.le
  linarith only [hx,hy,ht]

private theorem mesh {f : ℝ → ℝ} (hf : ∀ p q : ℝ, |p| ≤ 1 → |q| ≤ 1 →
    |f p - f q| ≤ C*((p-q)^2+δ)) (hC : 0 ≤ C) (hp : |p| ≤ 1)
    (hn : 0 < n) (hi : i ≤ n) :
    |f ((i:ℝ)/n*p) - f 0| ≤ i*(C*((1/(n:ℝ))^2+δ)) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hh (j : ℕ) (hj : j ≤ n) : |(j:ℝ)/n*p| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (j:ℝ)/n by positivity)]
    simpa using mul_le_mul ((div_le_one hn').mpr (Nat.cast_le.mpr hj)) hp
      (abs_nonneg _) zero_le_one
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' := (Nat.le_succ i).trans hi
    have he := hf _ _ (hh (i+1) hi) (hh i hi')
    have h₁ : |(↑(i+1:ℕ):ℝ)/n*p-i/n*p| ≤ 1/(n:ℝ) := by
      rw [Nat.cast_add,Nat.cast_one,show ((i:ℝ)+1)/n*p-i/n*p = (1/(n:ℝ))*p by ring,
        abs_mul,abs_of_nonneg (show 0 ≤ 1/(n:ℝ) by positivity)]
      exact mul_le_of_le_one_right (by positivity) hp
    have h₂ := sq_le_sq.mpr (h₁.trans (le_abs_self _))
    have hh' := (abs_sub_le _ _ _).trans (add_le_add
      (he.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl) hC)) (ih hi'))
    exact hh'.trans_eq (by push_cast; ring)

theorem subdivide (f : ℝ → ℝ)
    (hf : ∀ p q : ℝ, |p| ≤ 1 → |q| ≤ 1 → |f p - f q| ≤ C*((p-q)^2+δ))
    (hC : 0 ≤ C) (hδ : 0 < δ) (hd : δ ≤ 1) (hp : |p| ≤ 1) :
    |f p - f 0| ≤ 3*C*√δ := by
  let n := ⌈1/√δ⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr : 0 < √δ := by positivity
  have h₁ : 1/√δ ≤ n := Nat.le_ceil _
  have h₂ : (n:ℝ) < 1/√δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hi := mesh hf hC hp hn le_rfl
  rw [div_self hn'.ne',one_mul] at hi
  have hh : 1/(n:ℝ) ≤ √δ := by
    rw [div_le_iff₀ hn',mul_comm]
    exact (div_le_iff₀ hr).mp h₁
  have hx := mul_le_mul_of_nonneg_right h₂.le hδ.le
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul,div_sqrt] at hx
  have hy := sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hd⟩
  have hz : δ ≤ √δ := by nlinarith only [sq_sqrt hδ.le,hy,hr]
  apply hi.trans
  calc (n:ℝ)*(C*((1/(n:ℝ))^2+δ))
      _ = C*(1/(n:ℝ)+n*δ) := by field_simp
      _ ≤ C*(3*√δ) := mul_le_mul_of_nonneg_left (by linarith only [hh,hx,hz]) hC
      _ = _ := by ring

end
end KPZ.Jump
