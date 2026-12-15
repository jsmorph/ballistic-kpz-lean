module

public import KPZ.Response.CoarseProject
public import KPZ.Response.LocalCover

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

/-- A conditional probability bound, expressed against exterior events. -/
structure Rare (W : Set Tile) (B : Set Input) (τ : ℝ≥0∞) : Prop where
  measurable : MeasurableSet B
  bound : ∀ {U}, MeasurableSet U → Depends Wᶜ U → law (U ∩ B) ≤ τ * law U

structure Layer where
  centers : Finset Tile
  box : Tile → Set Tile
  probe : Tile → Set Input
  bad : Tile → Set Input

structure Controlled (L : Layer) (M τ : ℝ≥0∞) : Prop where
  measurable : ∀ i ∈ L.centers, MeasurableSet (L.probe i)
  rare : ∀ i ∈ L.centers, Rare (L.box i) (L.bad i) τ
  second : ∀ ⦃s⦄, s ⊆ L.centers → ∀ ⦃U⦄, MeasurableSet U →
    (∀ i ∈ s, Depends (L.box i)ᶜ U) → Coarse.moment s U L.probe 2 ≤ M * law U

variable {W : Set Tile} {B U : Set Input} {M τ σ : ℝ≥0∞} {L : Layer} {i : Tile}

def choices (L : Layer) (W : Set Tile) := L.centers.filter fun i => L.box i ⊆ W

theorem choice_iff : i ∈ choices L W ↔ i ∈ L.centers ∧ L.box i ⊆ W := Finset.mem_filter

def accepts (L : Layer) (i : Tile) (B : Set Input) :=
  likely (L.box i) (B ∩ L.probe i) (1/2)

theorem accepts_measurable (h : Controlled L M τ) (hi : i ∈ L.centers) (hB : MeasurableSet B) :
    MeasurableSet (accepts L i B) :=
  likely_measurable (hB.inter (h.measurable i hi)) _ _

theorem accepts_exterior (L : Layer) (i : Tile) (B : Set Input) :
    Depends (L.box i)ᶜ (accepts L i B) :=
  likely_outside _ _ _

theorem step (h : Controlled L M τ) (hb : Rare W B σ) (hm : MeasurableSet U)
    (hu : Depends Wᶜ U) :
    (∑ i ∈ choices L W, law (U ∩ accepts L i B)) ≤ 2*(M*σ)^(1/2:ℝ)*law U := by
  have hd : ∀ i ∈ choices L W, Depends (L.box i)ᶜ U :=
    fun _ hi => hu.mono (Set.compl_subset_compl.mpr (choice_iff.mp hi).2)
  have hs : choices L W ⊆ L.centers := Finset.filter_subset _ _
  exact project_half (fun _ hi => h.measurable _ (hs hi)) (h.second hs hm hd)
    hb.measurable (hb.bound hm hu) hm hd

end Nest

end Coordinates

end Response

end
end KPZ
