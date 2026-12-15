module

public import KPZ.TiltLaw.Shift

@[expose] public section

namespace KPZ.TiltLaw

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Drift Equilibrium KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T V : ℝ≥0} {w : Pair}
  {n m j : ℕ}

private theorem pointwise (r ε : ℝ) :
    2*ε*|exp r - 1| ≤ (exp r - 1 - r) + 2*ε^2*(exp r + 1) := by
  let s := exp (r/2)
  have hs : exp r = s^2 := by
    rw [show r = r/2+r/2 by ring,exp_add]
    exact (sq _).symm
  have h₁ : (s-1)^2 ≤ exp r - 1 - r := by
    rw [hs]
    nlinarith [show r/2 + 1 ≤ s from add_one_le_exp _]
  have h₂ : ε^2*(s+1)^2 ≤ 2*ε^2*(exp r + 1) := by
    rw [hs,mul_assoc]
    nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (s-1))]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [hs]
  rcases le_total 0 (s^2-1) with h|h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (s-1-ε*(s+1))]
  rw [abs_of_nonpos h]
  nlinarith [sq_nonneg (s-1+ε*(s+1))]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : Ω → ℝ}

theorem entropy (hR : Integrable R μ) (h : (∫ w, exp (R w) ∂μ) = 1) (ε : ℝ) :
    2*ε*(∫ w, |exp (R w) - 1| ∂μ) ≤ 4*ε^2 - ∫ w, R w ∂μ := by
  have he := Integrable.of_integral_ne_zero (h.trans_ne one_ne_zero)
  have hi : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  have hh := integral_mono (((he.sub hi).abs).const_mul (2*ε))
    (((he.sub hi).sub hR).add ((he.add hi).const_mul (2*ε^2)))
    (fun w => pointwise (R w) ε)
  simp only [Pi.sub_apply,Pi.add_apply] at hh
  erw [integral_const_mul,integral_add ((he.sub hi).sub hR) ((he.add hi).const_mul _),
    integral_sub (he.sub hi) hR,integral_sub he hi,integral_const_mul,integral_add he hi,
    h,integral_const] at hh
  simp only [probReal_univ,one_smul] at hh
  linarith only [hh]

theorem test_bound {G : Ω → ℝ} (hG : Measurable G) (hb : ∀ w, |G w| ≤ C)
    (hR : Integrable R μ) (h : (∫ w, exp (R w) ∂μ) = 1) (hε : 0 < ε) :
    2*ε*|(∫ w, exp (R w)*G w ∂μ) - ∫ w, G w ∂μ| ≤ C*(4*ε^2 - ∫ w, R w ∂μ) := by
  have he := Integrable.of_integral_ne_zero (h.trans_ne one_ne_zero)
  obtain ⟨w₀,hw₀⟩ := (ae_of_all μ hb).exists
  have hC : 0 ≤ C := (abs_nonneg _).trans hw₀
  have hi : Integrable G μ := (integrable_const C).mono' hG.aestronglyMeasurable
    (ae_of_all _ fun w => by simpa using hb w)
  have hp : Integrable (fun w => exp (R w)*G w) μ :=
    (he.mul_const C).mono' (he.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hb w) (exp_pos _).le)
  rw [← integral_sub hp hi]
  have hb' := (he.sub (integrable_const (1:ℝ))).abs.const_mul C
  have ht := abs_integral_le_integral_abs.trans (integral_mono (hp.sub hi).abs hb'
    (fun w => by
      change |exp (R w)*G w-G w| ≤ C*|exp (R w)-1|
      rw [← sub_one_mul,abs_mul,mul_comm]
      gcongr
      exact hb w))
  simp only [Pi.sub_apply,integral_const_mul] at ht
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*ε)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (entropy hR h ε) hC

end
end KPZ.TiltLaw
