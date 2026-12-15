module

public import KPZ.CurrentDerivatives.Laplace
public import KPZ.ThreeJump.Expansion

@[expose] public section

namespace KPZ.CurrentDerivatives

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal ContDiff
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift ThreeJump Set
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}
  {a b c d p q r s t u R L C D M K : ℝ} {i j k m n : ℕ} {x y v z : Slopes}

open Jump (energy)
open Response (NormBound)

def gradient (L : ℝ) (f : Line) : Functional :=
  (Drift.gap (-L) 0 f / (2 * √L)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (Drift.gap 0 L f / (2 * √L)) • ContinuousLinearMap.snd ℝ ℝ ℝ

@[fun_prop] theorem continuous_gradient (L : ℝ) : Continuous (gradient L) := by
  unfold gradient
  fun_prop

theorem gradient_apply (L : ℝ) (f : Line) (x : Slopes) :
    gradient L f x = (Drift.gap (-L) 0 f / (2 * √L))*x.1 +
      (Drift.gap 0 L f / (2 * √L))*x.2 := rfl

theorem gradient_bound (L : ℝ) (f : Line) :
    ‖gradient L f‖ ≤ |Drift.gap (-L) 0 f / (2 * √L)| + |Drift.gap 0 L f / (2 * √L)| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [gradient_apply,Real.norm_eq_abs,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_snd_le x) (abs_nonneg _))

def cost (x : Slopes) := (x.1^2+x.2^2)/4

theorem energy_scaled (hL : 0 < L) (f : Line) (x : Slopes) :
    energy (-L) 0 L (x.1/√L) (x.2/√L) f = gradient L f x - cost x := by
  rw [energy,gradient_apply,cost,div_pow,div_pow,sq_sqrt hL.le]
  field_simp
  ring

theorem mgf (h : Brownian.Law σ 2) (ν : FieldLaw) (hL : 0 < L) (x : Slopes) :
    (∫ f, exp (gradient L f x) ∂(σ : Measure Line)) = exp (cost x) := by
  have he (f : Line) : exp (gradient L f x) =
      exp (cost x) * exp (energy (-L) 0 L (x.1/√L) (x.2/√L) f) := by
    rw [energy_scaled hL,← exp_add,add_sub_cancel]
  simp_rw [he]
  rw [integral_const_mul,Jump.mass h ν (neg_neg_of_pos hL) hL,mul_one]

private theorem majorant (a b t : ℝ) :
    exp (t*(|a|+|b|)) ≤
      exp (a*t+b*t) + exp (a*t+b*(-t)) +
      (exp (a*(-t)+b*t) + exp (a*(-t)+b*(-t))) := by
  have hs (x) : exp (t*|x|) ≤ exp (x*t) + exp (x*(-t)) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx,mul_comm t]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos hx,mul_neg,mul_comm t,mul_neg]
    exact le_add_of_nonneg_left (exp_pos _).le
  rw [mul_add,exp_add]
  apply (mul_le_mul (hs a) (hs b) (exp_pos _).le (by positivity)).trans
  simp only [exp_add]
  exact le_of_eq (by ring)

def price (t : ℝ) := √(4*exp ((2*t)^2/2))

theorem norm_bound (h : Brownian.Law σ 2) (ν : FieldLaw) (hL : 0 < L) (ht : 0 ≤ t) :
    NormBound (σ : Measure Line) (fun f => exp (t*‖gradient L f‖)) 2 (price t) := by
  let G (x : Slopes) := fun f => exp (gradient L f x)
  let u := 2*t
  have hi (x : Slopes) : Integrable (G x) (σ : Measure Line) :=
    Integrable.of_integral_ne_zero ((mgf h ν hL x).trans_ne (exp_ne_zero _))
  have hj := ((hi (u,u)).add (hi (u,-u))).add ((hi (-u,u)).add (hi (-u,-u)))
  have h₁ (f : Line) : exp (t*‖gradient L f‖)^2 ≤
      (G (u,u) + G (u,-u) + (G (-u,u) + G (-u,-u))) f := by
    rw [← exp_nat_mul,← mul_assoc,Nat.cast_ofNat]
    have hu : 0 ≤ u := by unfold u; positivity
    exact (exp_monotone (mul_le_mul_of_nonneg_left (gradient_bound _ _) hu)).trans
      (majorant _ _ u)
  apply Jump.norm_of_square (by fun_prop) (sqrt_nonneg _)
  · apply hj.mono' (by fun_prop)
    exact ae_of_all _ fun f => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h₁ _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hj
    (ae_of_all _ h₁)).trans ?_
  rw [integral_add' ((hi _).add (hi _)) ((hi _).add (hi _)),
    integral_add' (hi _) (hi _),integral_add' (hi _) (hi _),sq_sqrt (by positivity)]
  unfold G
  simp only [mgf h ν hL,cost,neg_sq]
  rw [show (u^2+u^2)/4 = (2*t)^2/2 by unfold u; ring]
  exact le_of_eq (by ring)

end
end KPZ.CurrentDerivatives
