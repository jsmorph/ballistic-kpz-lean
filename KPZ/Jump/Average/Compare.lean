module

public import KPZ.Jump.Average.Sum
public import KPZ.Jump.Control.Theorem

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

namespace Average

open Fixed

variable {P Q₀ : FieldLaw} {ρ : ProbabilityMeasure ℝ} {μ μ' : Measure Duo}
    {S T₀ : Set ℝ} {θ : Params}

theorem triangle {x y z : ℂ} (h : ‖x-y‖ ≤ a) (g : ‖y-z‖ ≤ b) :
    ‖x-z‖ ≤ a+b := by
  rw [← dist_eq_norm] at h g ⊢
  exact (dist_triangle _ _ _).trans (add_le_add h g)

theorem Estimates.compare (h : Estimates θ σ P Q₀ ρ u K M)
    (hp : Normalized σ P) (hq : Normalized σ Q₀)
    (Γ : Slide (base σ P τ M) (base σ Q₀ τ M) M (gapSize u) (error u))
    (hr : ∀ j, j ≤ count M (gapSize u) → Except (Γ.law j)
      (10*error u) (Regular M (gapSize u) (fluct u))) :
    ‖pairingMany σ P Q₀ P ρ τ θ.s θ.t θ.α θ.x θ.β θ.z -
      pairingMany σ Q₀ Q₀ P ρ τ θ.s θ.t θ.α θ.x θ.β θ.z‖ ≤ (θ.n+2)*coefficient θ*(1/u^134) := by
  have h₁ := base_approx hp τ h.forward h.backward h.terminal h.inside
  have h₂ := base_approx hq τ h.forward h.backward h.terminal h.inside
  have h₃ := mean_marginal ((Γ.final h.forward.size (gapSize_pos h.positive)).mono
    Subset.rfl (subset_univ (Icc (-M) M)) le_rfl)
    ρ P Q₀ θ isCompact_Icc isCompact_Icc
  have h₄ := mean_marginal (Γ.initial.mono (subset_univ (Icc (-M) M)) Subset.rfl le_rfl)
    ρ P Q₀ θ isCompact_Icc isCompact_Icc
  rw [norm_sub_rev] at h₂ h₃
  have hv := h.sum Γ hr
  unfold reading at hv
  have he := triangle (triangle h₁ h₃) (triangle hv (triangle h₄ h₂))
  exact he.trans (by linarith only [endpoint_cost θ (le_trans (by norm_num) h.large)])

theorem rate (hp : Normalized σ P) (hq : Normalized σ Q₀)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q₀)
    (had : Flat.Adjoint σ Q₀) (hρ : Averaging ρ)
    {n m : ℕ} (α x : Fin n → ℝ) (β z : Fin m → ℝ)
    (hl : (∑ j, α j) + ∑ i, β i = 0)
    (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∀ τ s t : Time, AtScale (u^4) τ →
      s.val ∈ Icc a b → t.val ∈ Icc a b →
      ‖pairingMany σ P Q₀ P ρ τ s t α x β z -
        pairingMany σ Q₀ Q₀ P ρ τ s t α x β z‖ ≤ C*(1/u^134) := by
  let θ : Params := ⟨n,m,⟨a,ha⟩,⟨a,ha⟩,α,x,β,z,hl⟩
  refine ⟨(θ.n+2)*coefficient θ,mul_pos (by positivity) (coefficient_pos θ),?_⟩
  filter_upwards [estimates hp hq hρ α x β z hl ha b,moving_gap hp hq hs hs' had 60] with
    u he hg τ s t hτ h₁ h₂
  obtain ⟨K,M,hm⟩ := he
  have hv := hm s t h₁ h₂
  obtain ⟨Γ,hr⟩ := hg τ hτ M hv.forward.size hv.forward.small
  exact hv.compare hp hq Γ hr

end Average

end
end KPZ.Jump
