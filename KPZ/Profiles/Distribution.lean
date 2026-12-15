module

public import KPZ.Profiles.Approximation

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

variable {ι : Type} [Fintype ι]

theorem finite_tests {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ι → ℝ} (hδ : 0 < δ)
    (h : ∀ i : ι, Except μ (δ/(Fintype.card ι + 1)) (fun ω => X ω i = Y ω i)) :
    Except μ δ (fun ω => X ω = Y ω) := by
  have hs : {ω | ¬ X ω = Y ω} ⊆ ⋃ i, {ω | ¬ X ω i = Y ω i} := by
    intro ω hω
    exact mem_iUnion.mpr (not_forall.mp (fun he => hω (funext he)))
  refine ((measureReal_mono hs (measure_ne_top _ _)).trans
    (measureReal_iUnion_fintype_le _)).trans ?_
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

def restrictedArray (m : ℕ) : C((Time × (ι → ℝ)) × Pair,ι → ℝ) :=
  ⟨fun z i => restricted m z.1.1 z.2 (z.1.2 i),by fun_prop⟩

theorem flow_distribution (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) (y : ι → ℝ) :
    TendstoInDistribution
      (fun j P i => output (κ j) (steps (κ j) τ) (position (κ j) (y i)) P)
      atTop (fun p₁ i => evolve τ p₁ (y i)) (fun _ => initial ρ) (σ.prod ν : Measure Pair) := by
  have hy := tendsto_pi_nhds.mpr (fun i => hl.point (y i))
  apply approximate hl ((hl.stepTime_limit τ).prodMk_nhds hy)
    (restrictedArray (ι := ι)) (fun _ => measurable_pi_iff.mpr fun _ => measurable_output _ _ _)
    (measurable_pi_iff.mpr fun _ => (ContinuousMap.measurable_eval _).comp (measurable_evolve _))
  · intro δ hδ
    have h := eventually_all.mpr (fun i => stationary_compact hρ hl τ (y i)
      (show 0 < δ/(Fintype.card ι + 1) by positivity))
    filter_upwards [h] with m hm
    filter_upwards [eventually_all.mpr hm] with j hj
    exact finite_tests hδ hj
  filter_upwards [optimized hρ hl] with p₁ hp
  filter_upwards [eventually_all.mpr (fun i => (hp τ).1.windows (y i))] with m hm
  exact funext hm

theorem current_distribution (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) :
    TendstoInDistribution (fun j => output (κ j) (steps (κ j) τ) 0)
      atTop (fun p₁ => evolve τ p₁ 0) (fun _ => initial ρ) (σ.prod ν : Measure Pair) := by
  have h := (flow_distribution hρ hl τ (fun _ : Unit => 0)).continuous_comp (continuous_apply ())
  have he (n : ℕ) : position n 0 = 0 := by simp [position]
  simpa only [Function.comp_def,he] using! h

theorem free_distribution (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) :
    TendstoInDistribution (fun j => freeOutput (κ j) (steps (κ j) τ))
      atTop (fun p₁ => evolve τ (flatten p₁) 0) (fun _ => initial ρ) (σ.prod ν : Measure Pair) := by
  let g (m : ℕ) : C(Time × Pair,ℝ) := ⟨fun z => restricted m z.1 (flatten z.2) 0,by fun_prop⟩
  apply approximate hl (hl.stepTime_limit τ) g (fun _ => measurable_freeOutput _ _)
    ((ContinuousMap.measurable_eval _).comp
      ((measurable_evolve τ).comp continuous_flatten.measurable))
  · exact fun _ hδ => flat_compact hl τ hδ
  filter_upwards [optimized hρ hl] with p₁ hp
  exact (hp τ).2.windows 0

end
end KPZ.Profiles
