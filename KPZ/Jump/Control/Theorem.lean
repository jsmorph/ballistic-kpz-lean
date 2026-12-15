module

public import KPZ.Jump.Control.Tracking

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

variable {P Q₀ : FieldLaw}

/-- A moving gap of width `u⁻⁷²` for a time step `u⁻¹²⁰`.  Its two exterior
marginals change by at most `6/u^(4*N)` per step.  The profiles differ by
at most `3/u^35` except on a set of probability at most `10/u^(4*N)`. -/
theorem moving_gap (h : Normalized σ P) (h' : Normalized σ Q₀)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q₀)
    (ha : Flat.Adjoint σ Q₀) (N : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ τ : Time, AtScale (u^4) τ → ∀ M : ℝ, 1 ≤ M → M ≤ u →
      ∃ Γ : Slide (base σ P τ M) (base σ Q₀ τ M) M (gapSize u) (1/u^(4*N)),
        ∀ i, i ≤ count M (gapSize u) → Except (Γ.law i) (10*(1/u^(4*N)))
          (Regular M (gapSize u) (fluct u)) := by
  have ht := tendsto_pow_atTop (α := ℝ) (show 4 ≠ 0 by decide)
  filter_upwards [ht.eventually (ready h h' hs hs' ha N),current_control h (4*N),
    current_control h' (4*N),brownian_control h.brownian (4*N),eventually_ge_atTop (1:ℝ)]
    with u h₁ h₂ h₃ h₄ hu τ hτ M hM hM'
  have hb := h₁ τ hτ M hM (hM'.trans (le_self_pow₀ hu (by decide)))
  change Ready σ P Q₀ τ M (gapSize u) (short (u^4)) (1/(u^4)^N) at hb
  rw [← pow_mul] at hb
  obtain ⟨Γ⟩ := hb.slide
  have hm : 0 ≤ M+2 := by linarith
  have hm' := add_le_add_left hM' 2
  refine ⟨Γ,fun _ hi => Γ.regular h h' hM hb.gap hb.small
    (fluct_pos (zero_lt_one.trans_le hu)).le (h₄ (M+2) hm hm')
    (h₂ τ hτ (M+2) hm hm' _) (h₃ τ hτ (M+2) hm hm' _) hi⟩

end
end KPZ.Jump
