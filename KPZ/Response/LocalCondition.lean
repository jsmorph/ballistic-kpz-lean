module

public import KPZ.Response.ClockHarris
public import KPZ.Response.Condition
public import KPZ.Response.ClockSwap

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

abbrev Noise := Input × unitInterval

def noiseLaw : Measure Noise := law.prod volume

instance : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance

def Depends (S : Set Tile) (A : Set Input) : Prop :=
  ∀ ⦃y w⦄, Set.EqOn y w S → (y ∈ A ↔ w ∈ A)

abbrev Increasing := Transport.Increasing law reading

theorem increasing {A : Set Input} {G : Set Input} (hg : ∀ᵐ y ∂law, y ∈ G)
    (h : ∀ y ∈ G, ∀ w ∈ G, y ≤ w → y ∈ A → w ∈ A) : Increasing A :=
  ⟨G,hg,fun _ hy _ hw he => h _ hy _ hw (reading_le_iff.mp he)⟩

variable {A : Set Input} {S : Set Tile}

private theorem conditional_fill (hm : MeasurableSet A) (hd : Depends S A) :
    MeasurePreserving (Function.uncurry (fill S)) (law.prod (ProbabilityTheory.cond law A))
      (ProbabilityTheory.cond law A) := by
  have hf : MeasurePreserving (Function.uncurry (fill S)) (law.prod law) law :=
    measurePreserving_fst.comp (swap_law S)
  have he : (Function.uncurry (fill S)) ⁻¹' A = Set.univ ×ˢ A := by
    ext p
    change fill S p.1 p.2 ∈ A ↔ p.1 ∈ Set.univ ∧ p.2 ∈ A
    simp [hd (fill_eqOn S p.1 p.2)]
  have hp := hf.restrict_preimage hm
  rw [he,← Measure.prod_restrict,Measure.restrict_univ] at hp
  rw [ProbabilityTheory.cond,Measure.prod_smul_right]
  exact hp.smul_measure _

private def divideNoise (S : Set Tile) (p : Input × Noise) : Input × Noise :=
  (fill S p.1 p.2.1,fill S p.2.1 p.1,p.2.2)

private theorem divideNoise_law (S : Set Tile) :
    MeasurePreserving (divideNoise S) (law.prod noiseLaw) (law.prod noiseLaw) := by
  have h := measurePreserving_prodAssoc law law (volume : Measure unitInterval)
  exact h.comp (((swap_law S).prod (MeasurePreserving.id _)).comp (h.symm _))

/-- Conditioning reads and changes only the prescribed tiles. -/
theorem local_condition (hm : MeasurableSet A) (hd : Depends S A)
    (hi : Increasing A) (hp : law A ≠ 0) :
    ∃ g : Input × Noise → Input,
      MeasurePreserving g (law.prod noiseLaw) (ProbabilityTheory.cond law A) ∧
      (∀ y z, Set.EqOn y (g (y,z)) Sᶜ) ∧
      (∀ ⦃y w⦄, Set.EqOn y w S → ∀ z, Set.EqOn (g (y,z)) (g (w,z)) S) ∧
      ∀ᵐ p ∂law.prod noiseLaw, p.1 ≤ g p := by
  let := input_borel
  obtain ⟨f,hf,ho⟩ := associated.sample reading_continuous hm hi hp
  let g := fun (p : Input × Noise) => fill S (divideNoise S p).1 (f (divideNoise S p).2)
  have ht := divideNoise_law S
  refine ⟨g,(conditional_fill hm hd).comp (((MeasurePreserving.id law).prod hf).comp ht),?_,?_,?_⟩
  · intro y z i h
    change i ∉ S at h
    simp [g,divideNoise,h]
  · intro y w h z i hs
    have he : fill S z.1 y = fill S z.1 w := by
      funext j
      by_cases hj : j ∈ S
      · simp [hj,h hj]
      · simp [hj]
    simp [g,divideNoise,hs,he]
  · have hs : MeasurePreserving Prod.snd (law.prod noiseLaw) noiseLaw := measurePreserving_snd
    filter_upwards [(hs.comp ht).quasiMeasurePreserving.ae ho] with p h
    have he : fill S p.2.1 p.1 ≤ f (divideNoise S p).2 := reading_le_iff.mp h
    intro i
    by_cases hi : i ∈ S
    · simpa only [g,fill_inside hi] using he i
    · simp [g,divideNoise,hi]

end Coordinates

end Response

end
end KPZ
