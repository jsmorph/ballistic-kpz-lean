module

public import KPZ.Response.ClockBK

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Rings

private theorem regular_zero : Regular 0 := by
  refine ⟨fun _ _ => funext fun _ => rfl, fun _ _ => Eventually.of_forall fun _ _ _ h => ?_⟩
  exact (h rfl).elim

/-- A decreasing constraint on the common input can be kept on the
first independent input.  Adjoining the failure of the constraint as a
one-sided witness adds the same probability to each side of the bound. -/
theorem capped {A D : Set (Input × Input)} {C : Set Input}
    (hm : MeasurableSet A) (hc : MeasurableSet C) (hi : Increasing Cᶜ)
    (h : ∀ᵐ q ∂law.prod law, ∀ p ∈ D, Regular p.1 → Regular p.2 → p ≤ q → q ∈ A) :
    law (C ∩ pieces D) ≤ (law.prod law) (Prod.fst ⁻¹' C ∩ A) := by
  let F : Set (Input × Input) := Prod.fst ⁻¹' Cᶜ
  have hf : MeasurableSet F := measurable_fst hc.compl
  have hp : MeasurePreserving Prod.fst (law.prod law) law := measurePreserving_fst
  have hb : law (pieces (D ∪ F)) ≤ (law.prod law) (A ∪ F) := by
    apply bound (hm.union hf)
    filter_upwards [h,hp.quasiMeasurePreserving.ae regular] with q hq hr p h' hx hy he
    exact h'.imp (fun hd => hq p hd hx hy he) (fun hf => hi hx hr he.1 hf)
  refine ENNReal.le_of_add_le_add_right (measure_ne_top law Cᶜ) ?_
  have hd : Disjoint (C ∩ pieces D) Cᶜ := Set.disjoint_left.mpr fun _ h h' => h' h.1
  rw [← measure_union hd hc.compl]
  have h₁ : law ((C ∩ pieces D) ∪ Cᶜ) ≤ law (pieces (D ∪ F)) := by
    apply measure_mono_ae
    filter_upwards [regular] with x hx hh
    rcases hh with ⟨_,p,hp,h₁,h₂,h₃⟩|he
    · exact ⟨p,Or.inl hp,h₁,h₂,h₃⟩
    exact ⟨(x,0),Or.inr he,hx,regular_zero,by simp⟩
  refine h₁.trans (hb.trans ?_)
  rw [← hp.measure_preimage hc.compl.nullMeasurableSet]
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  rintro q (hq|hq)
  · exact (em (q.1 ∈ C)).imp (fun h => ⟨h,hq⟩) id
  exact Or.inr hq

end Rings

end Coordinates

end Response

end
end KPZ
