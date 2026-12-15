module

public import KPZ.JointLaw.Grid.Parameter
public import KPZ.Jump.Control.Scale

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

open KPZDirectedLandscape Intrinsic Geodesics Comparison.Endpoint

variable {x y h c D B Δ : ℝ} {f g F H K U V : Line}

variable {M : ℝ}

def multiplier := exp 2 * (16777216+8) * 2 + 1 + 12*exp 1

theorem center_rate (hu : 1 ≤ u) (hD : 1 ≤ D) (hm : 1 ≤ M)
    (he : exp (-u) ≤ 1/(M^3 * u^10))
    (h₁ : exp (-Right.rate * n / 2) ≤ 1/(D^3 * u^25))
    (h₂ : exp (-6*n) ≤ 1/(M^3 * u^10)) :
    centerError (u^4/M) ((1/(D*u))^2) u n ≤ multiplier * (1/(M^3 * u^10)) := by
  let A := D^3 * u^15 / M^3
  let T := 1/(D^3*u^25)
  let P := 1/(M^3*u^10)
  have heq : A*T = P := by unfold A T P;field_simp
  have ha : 0 < A := by unfold A;positivity
  have ht : T ≤ 1 := by
    unfold T
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) (one_le_pow₀ hu)
  have h₀ : exp (-u) ≤ A := he.trans (heq.ge.trans (mul_le_of_le_one_right ha.le ht))
  have hr : Right.rate ≤ 1 := measureReal_le_one
  have h₃ : exp (-6*n) ≤ T := by
    apply le_trans _ h₁
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) n)]
  have hl : (u^4/M)^3 / (√((1/(D*u))^2))^3 = A := by
    rw [sqrt_sq (by positivity)]
    unfold A
    field_simp
  unfold centerError testError
  rw [mul_div_assoc,hl]
  have h₄ : 16777216*A + 8*exp (-u) ≤ (16777216+8)*A := by linarith only [h₀]
  have h₅ : exp (-Right.rate * n / 2)+exp (-6*n) ≤ 2*T := by
    rw [two_mul];exact add_le_add h₁ h₃
  calc
    _ ≤ exp 2 * ((16777216+8)*A) * (2*T) + P + 12*exp 1*P := by gcongr
    _ = multiplier * P := by rw [← heq];unfold multiplier;ring

theorem total_rate (hu : 100 ≤ u) (ha : 0 < a) (hC : multiplier ≤ u) (hm : 1 ≤ M)
    (he : exp (-u) ≤ 1/(M^3 * u^10))
    (hc : (Jump.count u ((1/M)^2):ℝ) ≤ M^2*u^2)
    (hb : centerError a t u n ≤ multiplier * (1/(M^3 * u^10))) :
    totalError u (1/M) a t n ≤ 1/(M*u^5) := by
  have hu' : 1 ≤ u := by linarith
  have h₀ : 0 < multiplier := by unfold multiplier;positivity
  have h₁ : 0 ≤ centerError a t u n := by
    unfold centerError testError
    positivity
  let P := 1/(M^3 * u^10)
  have heq : 1/(M*u^5) = (M^2*u^5)*P := by unfold P;field_simp
  unfold totalError
  rw [heq]
  have hx : 2*u ≤ M^2*u^3 :=
    calc
      _ ≤ u^2 := by nlinarith
      _ ≤ u^3 := pow_le_pow_right₀ hu' (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm)
  have hy : 2*u^3 ≤ u^5 := by
    rw [show (5:ℕ) = 3+2 from rfl,pow_add]
    exact (mul_comm _ _).le.trans
      (mul_le_mul_of_nonneg_left (show 2 ≤ u^2 by nlinarith) (by positivity))
  calc
    _ ≤ u*P + u*P + M^2*u^2*(u*P) := by gcongr; exact hb.trans (by gcongr)
    _ = (2*u+M^2*u^3)*P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      linarith only [hx,mul_le_mul_of_nonneg_left hy (sq_nonneg M)]) (by unfold P; positivity)

theorem parameters (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ u : ℝ in atTop,
      ∃ a t : ℝ, ∃ n : ℕ, Works u (1/u^m) (u^k) a t n ∧
        totalError u (1/u^m) a t n ≤ 1/u^(m+5) := by
  filter_upwards [choices k] with m hm
  filter_upwards [hm,eventually_ge_atTop 100,eventually_ge_atTop multiplier]
    with u hv hu hC
  obtain ⟨he,n,hn,h₁,h₂⟩ := hv
  have hu' : 1 ≤ u := by linarith
  have hw := feasible hu (one_le_pow₀ hu') hn
  have hb := center_rate hu' (one_le_pow₀ hu') (one_le_pow₀ hu') he h₁ h₂
  refine ⟨_,_,n,hw,?_⟩
  rw [pow_add]
  apply total_rate hu hw.barrier hC (one_le_pow₀ hu') he _ hb
  rw [div_pow,one_pow,← pow_mul,← pow_add]
  exact Jump.count_rate (by linarith) (by linarith) (by linarith) _

end
end KPZ.JointLaw.Branch
