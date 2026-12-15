module

public import KPZ.Response.LocalCondition
public import KPZ.Response.ManyRings

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

variable {S T : Set Tile} {A U V : Set Input}

theorem Depends.mono (h : Depends S A) (he : S ⊆ T) : Depends T A :=
  fun _ _ hw => h (hw.mono he)

theorem Depends.iInter {ι : Type*} {B : ι → Set Input}
    (h : ∀ i, Depends S (B i)) : Depends S (⋂ i, B i) := by
  intro _ _ he
  simp only [Set.mem_iInter]
  exact forall_congr' fun i => h i he

theorem Depends.iUnion {ι : Type*} {B : ι → Set Input}
    (h : ∀ i, Depends S (B i)) : Depends S (⋃ i, B i) := by
  intro _ _ he
  simp only [Set.mem_iUnion]
  exact exists_congr fun i => h i he

/-- A local event has a measurable cover that reads the same tiles and
preserves its outer probability. -/
theorem Depends.cover (h : Depends S A) :
    ∃ B, A ⊆ B ∧ MeasurableSet B ∧ Depends S B ∧ law B = law A := by
  let f (p : Pair) := fill S p.2 p.1
  let U := f ⁻¹' toMeasurable law A
  let B := {x | law (Prod.mk x ⁻¹' U) = 1}
  have hp : MeasurePreserving f (law.prod law) law := measurePreserving_snd.comp (swap_law S)
  have hu : MeasurableSet U := (measurableSet_toMeasurable _ _).preimage hp.measurable
  have hm : MeasurableSet B := measurableSet_eq_fun (measurable_measure_prodMk_left hu)
    measurable_const
  have he : A ⊆ B := by
    intro x hx
    have ht : Prod.mk x ⁻¹' U = Set.univ :=
      Set.eq_univ_of_forall fun y => subset_toMeasurable _ _
        ((h (fill_eqOn S y x)).mpr hx)
    change law (Prod.mk x ⁻¹' U) = 1
    rw [ht,measure_univ]
  refine ⟨B,he,hm,?_,le_antisymm ?_ (measure_mono he)⟩
  · intro x y hxy
    have hh : Prod.mk x ⁻¹' U = Prod.mk y ⁻¹' U := by
      ext w
      have hf : f (x,w) = f (y,w) := by
        funext i
        by_cases hi : i ∈ S
        · simp [f,hi,hxy hi]
        · simp [f,hi]
      change f (x,w) ∈ toMeasurable law A ↔ f (y,w) ∈ toMeasurable law A
      rw [hf]
    exact iff_of_eq (congrArg (fun R => law R = 1) hh)
  · rw [← lintegral_indicator_one hm,← measure_toMeasurable A,
      ← hp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      Measure.prod_apply hu]
    exact lintegral_mono (Set.indicator_le fun x hx => le_of_eq
      (show law (Prod.mk x ⁻¹' U) = 1 from hx).symm)

theorem Regular.restrict {x : Input} (hx : Regular x) (S : Set Tile) :
    Regular (fill S 0 x) := by
  constructor
  · intro n i
    by_cases hi : i ∈ S
    · simp only [fill_inside hi,hx.merge n i]
    · rw [fill_outside hi]
      funext k
      simp [Coordinates.merge]
  · intro m B
    filter_upwards [hx.sparse m B] with n hn k
    apply (hn k).of_le
    intro i
    change fill S 0 x (m,i.val) n k ≤ x (m,i.val) n k
    by_cases hi : (m,i.val) ∈ S <;> simp [hi]

namespace Rings

private theorem restrict_pieces (hu : Depends S U) (hv : Depends S V)
    {x y : Input} (hxy : Set.EqOn x y S) (hx : x ∈ pieces (U ×ˢ V)) :
    y ∈ pieces (U ×ˢ V) := by
  obtain ⟨⟨u,v⟩,⟨h₁,h₂⟩,hr,hs,hl⟩ := hx
  refine ⟨(fill S 0 u,fill S 0 v),⟨(hu (fill_eqOn S _ _)).mpr h₁,
    (hv (fill_eqOn S _ _)).mpr h₂⟩,hr.restrict S,hs.restrict S,?_⟩
  intro i
  by_cases hi : i ∈ S
  · simpa only [Pi.add_apply,fill_inside hi,hxy hi] using hl i
  · simp [hi]

theorem pieces_depends (hu : Depends S U) (hv : Depends S V) :
    Depends S (pieces (U ×ˢ V)) :=
  fun _ _ hxy => ⟨restrict_pieces hu hv hxy,restrict_pieces hu hv hxy.symm⟩

end Rings

end Coordinates

end Response

end
end KPZ
