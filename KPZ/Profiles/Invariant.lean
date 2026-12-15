module

public import KPZ.Profiles.Distribution

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

variable {p₁ : Pair} {F : Intrinsic.Passage} {f : Line}

open Comparison.Endpoint
variable {P : Sample} {w : Profile} {ω : Slice}

def update (τ : Time) (p₁ : Pair) := recenter 0 (evolve τ p₁)

@[fun_prop]
theorem measurable_update (τ : Time) : Measurable (update τ) :=
  (continuous_recenter_left _).measurable.comp (measurable_evolve _)

@[simp]
theorem update_eval (τ : Time) (p₁ : Pair) (u : ℝ) :
    update τ p₁ u = evolve τ p₁ u - evolve τ p₁ 0 := by
  simp [update,recenter]

theorem finite_update (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) (y : Fin m → ℝ) :
    (σ.prod ν : Measure Pair).map (fun p₁ i => update τ p₁ (y i)) =
      (σ : Measure Line).map (fun f i => f (y i)) := by
  let v : Option (Fin m) → ℝ := fun i => i.elim 0 y
  let g : (Option (Fin m) → ℝ) → (Fin m → ℝ) := fun z i => z (some i) - z none
  have hg : Continuous g := continuous_pi fun _ =>
    (continuous_apply _).sub (continuous_apply _)
  have hf := (flow_distribution hρ hl τ v).continuous_comp hg
  have hy := tendsto_pi_nhds.mpr (fun i => hl.point (y i))
  have hX (j : ℕ) : MeasurePreserving
      (scaled (κ j) ∘ fresh (steps (κ j) τ)) (initial ρ) (lineLaw ρ (κ j)) :=
    (scaled_law _ _).comp (fresh_law hρ _)
  let e : C((Fin m → ℝ) × Line,Fin m → ℝ) :=
    ⟨fun p i => p.2 (p.1 i),by fun_prop⟩
  have he := moving hl.profile hX e hy
  have h := tendsto_nhds_unique hf.tendsto (he.tendsto.congr' (by
    filter_upwards [hl.positive] with j hj
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.map_congr
    filter_upwards with P
    funext i
    change scaled (κ j) (fresh (steps (κ j) τ) P) (point (κ j) (y i)) =
      output (κ j) _ (position (κ j) (y i)) P - output (κ j) _ (position (κ j) 0) P
    rw [show position (κ j) 0 = 0 by simp [position],output_diff hj]))
  have hh := congrArg (fun μ : ProbabilityMeasure (Fin m → ℝ) => (μ : Measure (Fin m → ℝ))) h
  change (σ.prod ν : Measure Pair).map (fun p₁ i => evolve τ p₁ (y i) - evolve τ p₁ 0) =
    (σ : Measure Line).map (fun f i => f (y i)) at hh
  simpa only [update_eval] using hh

theorem invariant (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time) :
    MeasurePreserving (update τ) (σ.prod ν : Measure Pair) σ := by
  refine ⟨measurable_update τ,?_⟩
  rw [← ProbabilityMeasure.toMeasure_map]
  apply congrArg (fun μ : LineLaw => (μ : Measure Line))
  apply eq_of_fieldMarginal_eq_on_dense dense_univ
  intro m y
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_fieldMarginal,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_fieldMarginal_eval _) (measurable_update _),toMeasure_fieldMarginal]
  exact finite_update hρ hl τ (fun i => y i)

end
end KPZ.Profiles
