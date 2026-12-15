module

public import KPZ.Jump.Average.Difference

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

def reading (θ : Params) (ρ : ProbabilityMeasure ℝ) (P Q : FieldLaw) (M : ℝ)
    (μ : Measure Duo) := mean θ ρ μ P Q (Icc (-M) M) (Icc (-M) M)

variable (Γ : Slide (base σ P τ M) (base σ Q₀ τ M) M (gapSize u) (error u))
    (hr : ∀ j, j ≤ count M (gapSize u) → Except (Γ.law j)
      (10*error u) (Regular M (gapSize u) (fluct u)))

include hr in
theorem Estimates.move (h : Estimates θ σ P Q₀ ρ u K M)
    (hi : i < count M (gapSize u)) :
    ‖reading θ ρ P Q₀ M (Γ.law (i+1))-reading θ ρ P Q₀ M (Γ.law i)‖ ≤
      coefficient θ * (error u + weight θ σ P u M (center M (gapSize u) i)*(1/u^138)) := by
  have hs := cut_outside h.forward.size (gapSize_pos h.positive) (gap_small h.large) hi.le
  have hu : 1 ≤ u := le_trans (by norm_num) h.large
  have he := Γ.move i hi
  have h₁ := h.difference hs (hr i hi.le) (Γ.right i hi.le)
  have h₂ := h.difference hs (hr (i+1) hi) (Γ.right (i+1) hi)
  have hb := mean_marginal (he.1.mono (subset_univ (Icc (-M) M)) Subset.rfl le_rfl)
    ρ P Q₀ θ isCompact_Icc hs.compact
  have hc := mean_marginal (he.2.mono Subset.rfl (subset_univ (Icc (-M) M)) le_rfl)
    ρ P Q₀ θ hs.compact isCompact_Icc
  have hd := mean_marginal (he.2.mono Subset.rfl (subset_univ _) le_rfl)
    ρ P Q₀ θ hs.compact hs.compact
  rw [norm_sub_rev]
  exact (compare_four h₁ h₂ hb hc hd).trans (movement_cost θ hu (Finset.sum_nonneg fun _ _ => measureReal_nonneg))

include hr in
theorem Estimates.sum (h : Estimates θ σ P Q₀ ρ u K M) :
    ‖reading θ ρ P Q₀ M (Γ.law (count M (gapSize u))) -
      reading θ ρ P Q₀ M (Γ.law 0)‖ ≤ (θ.n+1)*coefficient θ*(1/u^134) := by
  let f := fun i => reading θ ρ P Q₀ M (Γ.law i)
  let n := count M (gapSize u)
  have hn := count_gap (le_trans (by norm_num) h.large) h.forward.size h.forward.small
  have hu : 1 ≤ u := le_trans (by norm_num) h.large
  change ‖f n-f 0‖ ≤ _
  rw [← Finset.sum_range_sub f n]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun _ hi => h.move Γ hr (Finset.mem_range.mp hi))).trans
      (sum_cost θ hu hn h.total))

end Average

end
end KPZ.Jump
