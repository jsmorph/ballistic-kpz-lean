module

public import KPZ.Profiles.Interpolation
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Equicontinuity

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

open scoped UniformConvergence

variable {X : Type*} [MetricSpace X]

/-- Local bounds and local Lipschitz constants may depend on the center.
The estimates need only hold eventually along the sequence. -/
def LocalBounds (f : ℕ → C(X,ℝ)) : Prop :=
  ∀ x : X, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, |f n x| ≤ C ∧
    ∀ y, dist y x < δ → dist (f n y) (f n x) ≤ C * dist y x

variable {f : ℕ → C(X,ℝ)}

theorem LocalBounds.equicontinuous (h : LocalBounds f) :
    Equicontinuous (fun (g : range f) (x : X) => g.1 x) := by
  intro x
  obtain ⟨δ,C,hδ,hC,hb⟩ := h x
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  have ht : ∀ᶠ y in 𝓝 x, ∀ i ∈ Iio N, dist (f i y) (f i x) < ε :=
    (eventually_all_finite (finite_Iio N)).mpr fun i _ =>
      Metric.tendsto_nhds.mp ((f i).continuous.tendsto x) ε hε
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨min r (min δ (ε/C)),by positivity,?_⟩
  intro y hy g
  obtain ⟨i,hi⟩ := g.property
  rw [← hi,dist_comm]
  obtain ⟨h₁,h₂,h₃⟩ := (lt_min_iff.mp hy).imp_right lt_min_iff.mp
  rcases lt_or_ge i N with h|h
  · exact hr' (Metric.mem_ball.mpr h₁) i h
  exact ((hN i h).2 y h₂).trans_lt ((lt_div_iff₀' hC).mp h₃)

theorem LocalBounds.pointwise (h : LocalBounds f) (x : X) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ g ∈ range f, g x ∈ K := by
  obtain ⟨δ,C,_,_,hb⟩ := h x
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  refine ⟨Icc (-C) C ∪ ((fun i => f i x) '' Iio N),
    isCompact_Icc.union ((finite_Iio N).image _).isCompact,?_⟩
  rintro _ ⟨i,rfl⟩
  rcases lt_or_ge i N with h|h
  · exact Or.inr ⟨i,h,rfl⟩
  exact Or.inl (abs_le.mp (hN i h).1)

/-- The closed embedding argument follows Armstrong, KPZ-directed-landscape,
`FieldProbability/Ascoli/HolderSets.lean` (9facc8a, Apache-2.0). -/
theorem LocalBounds.compact (h : LocalBounds f) : IsCompact (closure (range f)) := by
  let : T2Space (X →ᵤ[{A | IsCompact A}] ℝ) :=
    UniformOnFun.t2Space_of_covering
      (eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have he : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
      C(X,ℝ) → X →ᵤ[{A | IsCompact A}] ℝ) :=
    ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding,
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing
        |>.isComplete_range.isClosed⟩
  exact ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun (g : C(X,ℝ)) (x : X) => g x) (𝔖 := {A | IsCompact A})
    (fun _ hK => hK) he (fun K _ => h.equicontinuous.equicontinuousOn K)
    (fun _ _ x _ => h.pointwise x)

variable [LocallyCompactSpace X] [SecondCountableTopology X]

theorem LocalBounds.subseq (h : LocalBounds f) (κ : ℕ → ℕ) :
    ∃ (g : C(X,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => f (κ (φ j))) atTop (𝓝 g) := by
  obtain ⟨g,_,φ,hφ,hg⟩ := h.compact.tendsto_subseq
    (x := f ∘ κ) (fun _ => subset_closure (mem_range_self _))
  exact ⟨g,φ,hφ,hg⟩

end
end KPZ.Profiles
