module

public import KPZ.Drift.Cameron
public import KPZ.Drift.Moments
public import KPZ.Profiles.Theorem

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}

theorem second (h : Brownian.Law σ V) (x : ℝ) :
    (∫ f, (f x)^2 ∂(σ : Measure Line)) = V*|x| := by
  have h₁ := h.cov x x
  rw [covariance_eq_sub (finite h x) (finite h x),h.centered,mul_zero,sub_zero,
    sub_self,abs_zero,sub_zero] at h₁
  simp only [Pi.mul_apply,← pow_two] at h₁
  exact h₁.trans (by ring)

theorem scale_window (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ τ : Time,
      c*(A₀ τ)^2 ≤ V*W₀ τ ∧ V*W₀ τ ≤ C*(A₀ τ)^2 := by
  obtain ⟨c,hc,h₁⟩ := lower_limit hρ Fields.beta_upper_growth
  obtain ⟨C,hC,h₂⟩ := upper hρ (p₀ := 2) (by norm_num) (by norm_num)
  refine ⟨c^2,C^2,by positivity,by positivity,fun τ => ?_⟩
  have ha := hl.height_pos τ
  have hw := hl.width_pos τ
  have hf := finite h (W₀ τ)
  have hs := second h (W₀ τ)
  rw [abs_of_pos hw] at hs
  rw [← hs,← mul_pow,← mul_pow]
  constructor
  · apply le_trans (pow_le_pow_left₀ (by positivity) (h₁ hl τ) 2)
    have ht := variance_nonneg (fun f : Line => |f (W₀ τ)|) (σ : Measure Line)
    rw [variance_eq_sub (X := fun f : Line => |f (W₀ τ)|) hf.abs] at ht
    simp only [Pi.pow_apply,sq_abs] at ht
    exact sub_nonneg.mp ht
  have he := h₂ hl τ
  have hm := (he.mul (r := 1) he).mean le_rfl
  rw [← pow_two (C*A₀ τ)] at hm
  simp only [Pi.mul_apply,← pow_two] at hm
  exact le_trans (integral_mono hf.integrable_sq he.finite.integrable_sq
    (fun f => sq_le_sq.mpr ((le_maximum f (abs_of_pos hw).le).trans (le_abs_self _))))
    ((le_abs_self _).trans hm)

end
end KPZ.Drift
