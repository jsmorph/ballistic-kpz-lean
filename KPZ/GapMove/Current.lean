module

public import KPZ.GapMove.Scale
public import KPZ.Jump.Control.Tracking

@[expose] public section

namespace KPZ.GapMove

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set Jump Comparison.Endpoint

variable {ν P Q : FieldLaw} {σ : LineLaw} {τ : Time}
  {a b c d e l p q r s t u v x y z g δ ε M B C : ℝ} {i j k L N : ℕ}

theorem current (h : Normalized σ ν) (L N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ τ : Time, AtScale t τ → ∀ M : ℝ, 0 ≤ M → 2*M ≤ t^L →
      ∀ l : ℝ, Except (source σ ν τ l) (1/t^N) (Tracks (-M) M (tolerance τ (buffer t))) := by
  obtain ⟨C,p,hC,_,hc⟩ := current_cover h
  have hC₀ := zero_lt_one.trans_le hC
  filter_upwards [union_rate hC₀ L 20 N,bound_parameter hC₀ p,eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with t he hv ht hl τ hτ M hM hm l
  have ht₀ := zero_lt_one.trans_le ht
  have h₁ := hc τ (hτ.small ht) ((log t)^2) (one_le_pow₀ hl) M l
  rw [hτ.width ht₀] at h₁
  apply (h₁.mono (he M hM hm)).imp
  intro w hw
  apply hw.mono le_rfl le_rfl
  refine (mul_le_mul_of_nonneg_right hv (canonicalHeight_pos τ).le).trans ?_
  rw [hτ.height ht₀,tolerance_at hτ ht₀,show t*(1/t^10) = 1/t^9 by field_simp]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))

theorem oscillation (h : Brownian.Law σ 2) (L N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ τ : Time, AtScale t τ → ∀ M : ℝ, 0 ≤ M → 2*M ≤ t^L →
      Except (σ : Measure Line) (1/t^N) (Osc M (buffer t) (tolerance τ (buffer t))) := by
  filter_upwards [union_rate (show 0 < 4*exp 1 by positivity) L 18 N,
    eventually_gt_atTop (0:ℝ)] with t he ht τ hτ M hM hm
  apply ((global_oscillation h M ((log t)^2) (buffer_pos ht)).mono (he M hM hm)).imp
  intro f hf
  apply hf.mono
  have hs : √21 ≤ 5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
  rw [tolerance_at hτ ht,Real.sqrt_mul (by norm_num),buffer,
    show 1/t^18 = (1/t^9)^2 by ring,sqrt_sq (by positivity)]
  calc
    _ = (2*√21) * ((1/t^9)*(log t)^2) := by ring
    _ ≤ 900 * ((1/t^9)*(log t)^2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end
end KPZ.GapMove
