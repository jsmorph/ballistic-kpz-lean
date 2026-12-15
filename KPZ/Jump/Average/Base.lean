module

public import KPZ.Jump.Average.Input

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

theorem average_except {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {P : Ω × Ξ → Prop} (hs : MeasurableSet {w | ¬ P w})
    (h : ∀ᵐ x ∂μ, Except ν δ (fun y => P (x,y))) :
    Except (μ.prod ν) δ P := by
  rw [Comparison.Endpoint.Except,probability_right hs]
  have hm := partial_test ν (hs.preimage measurable_swap)
  exact (integral_mono_ae (hm.integrable μ) (integrable_const δ) h).trans_eq (by simp)

theorem base_approx (h : Normalized σ ν) (τ : Time)
    (hp : Controls σ P θ.t u K M) (hq : Controls σ Q₀ θ.s u K M)
    (hx : ∀ j, |θ.x j| ≤ K) (hz : ∀ᵐ W ∂(ρ : Measure ℝ), ∀ i, |θ.z i+W| ≤ K) :
    ‖pairingMany σ ν Q₀ P ρ τ θ.s θ.t θ.α θ.x θ.β θ.z -
      mean θ ρ (base σ ν τ M) P Q₀ (Icc (-M) M) (Icc (-M) M)‖ ≤
      2*(θ.m*error u + θ.n*error u) := by
  let μ := (ρ : Measure ℝ).prod ((σ.prod ν).prod (Q₀.prod P) : Measure Triple)
  let φ := Function.uncurry (vectorIntegrand τ θ.s θ.t θ.α θ.x θ.β θ.z)
  let ψ := probe θ (Icc (-M) M) (Icc (-M) M)
  let H := Prod.map (id : ℝ → ℝ) (input τ M)
  have hl : MeasurePreserving H μ (law ρ (base σ ν τ M) P Q₀) :=
    (MeasurePreserving.id _).prod (input_law σ ν P Q₀ τ M)
  have hf : Measurable φ := measurable_vectorIntegrand _ _ _ _ _ _ _
  have hg : Measurable ψ := (continuous_probe _ isCompact_Icc isCompact_Icc).measurable
  have hf' (w) : ‖φ w‖ = 1 := norm_vectorIntegrand _ _ _ _ _ _ _ _ _
  have hg' (w) : ‖ψ (H w)‖ = 1 := norm_probe _ _ _ _
  have hi : Integrable φ μ := .of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun w => (hf' w).le)
  have hj : Integrable (ψ ∘ H) μ := .of_bound
    (hg.comp hl.measurable).aestronglyMeasurable 1 (ae_of_all _ fun w => (hg' w).le)
  have he : Except μ (θ.m*error u + θ.n*error u) (fun w => φ w = ψ (H w)) := by
    refine average_except ((measurableSet_eq_fun hf (hg.comp hl.measurable)).compl) ?_
    filter_upwards [hz] with W hW
    exact input_agree h τ hp hq W hx hW
  have ha : pairingMany σ ν Q₀ P ρ τ θ.s θ.t θ.α θ.x θ.β θ.z = ∫ w, φ w ∂μ :=
    (integral_prod φ hi).symm
  rw [ha,mean,← hl.map_eq,integral_map hl.measurable.aemeasurable hg.aestronglyMeasurable]
  exact agree_mean hi hj hf' hg' he

end Average

end
end KPZ.Jump
