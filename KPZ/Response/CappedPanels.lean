module

public import KPZ.Response.CappedBK
public import KPZ.Response.HistoryBK
public import KPZ.Response.ExposurePanels

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Cylinder

open Exposure
open scoped ENNReal

variable {ι : Type} {r s : ι → History}

def Grows (r s : ι → History) : Prop := ∀ i, (r i).Sublist (s i)

def disjoint (D : Set ((ι → History) × (ι → History))) : Set (ι → History) :=
  {r | ∃ p ∈ D, ∀ i, Rings.Separate (r i) (p.1 i) (p.2 i)}

def Lower (C : Set (ι → History)) : Prop :=
  ∀ ⦃r s⦄, Grows r s → s ∈ C → r ∈ C

def Upper (D : Set ((ι → History) × (ι → History))) : Prop :=
  ∀ ⦃r s⦄, Grows r.1 s.1 → Grows r.2 s.2 → r ∈ D → s ∈ D

variable [Fintype ι] {q : ι → Interval} {t : ι → ℝ≥0}

theorem split_bound {C : Set (ι → History)} {D : Set ((ι → History) × (ι → History))}
    (hc : Lower C) (hd : Upper D) (B : Box)
    (hp : ∀ i, (q i).1 < (q i).2) (hs : Separated q)
    (ht : ∀ i, duration (q i).1 (q i).2 = t i) :
    panelLaw B t (C ∩ disjoint D) ≤
      ((panelLaw B t).prod (panelLaw B t)) (Prod.fst ⁻¹' C ∩ D) := by
  let f : Input → ι → History := fun x i => read x (q i).1 (q i).2 B
  have hf : MeasurePreserving f law (panelLaw B t) := by
    have hl := independent_law hp hs
    simp only [ht] at hl
    exact ((measurePreserving_pi _ _ fun i => clocks_in (t i) B).comp hl).comp timeline_law
  have hm {x y : Input} (hx : Regular x) (hy : Regular y) (h : x ≤ y) :
      Grows (f x) (f y) := fun _ => hx.read_sublist hy h _ _ _
  have hi : Rings.Increasing (f ⁻¹' C)ᶜ := fun _ _ hx hy h h' he =>
    h' (hc (hm hx hy h) he)
  rw [← hf.measure_preimage (MeasurableSet.of_discrete.nullMeasurableSet),
    ← (hf.prod hf).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  apply le_trans _ (Rings.capped (D := Prod.map f f ⁻¹' D)
    ((hf.prod hf).measurable (show MeasurableSet D from .of_discrete))
    (hf.measurable .of_discrete) hi ?_)
  · apply measure_mono_ae
    filter_upwards [regular] with x hx h
    obtain ⟨hx',p,hp',he⟩ := h
    obtain ⟨y,z,hy,hz,he',h⟩ := Rings.split_reads (B := fun _ => B) (r := p.1) (w := p.2)
      hx (fun i => (hp i).le) hs he
    exact ⟨hx',(y,z),hd (fun i => (h i).1) (fun i => (h i).2) hp',hy,hz,he'.le⟩
  have h₁ : MeasurePreserving Prod.fst (law.prod law) law := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (law.prod law) law := measurePreserving_snd
  filter_upwards [h₁.quasiMeasurePreserving.ae regular,h₂.quasiMeasurePreserving.ae regular]
    with _ hx hy _ hp hr hs h
  exact hd (hm hr hx h.1) (hm hs hy h.2) hp

theorem constant_bound {C : Set (ι → History)} {D : Set ((ι → History) × (ι → History))}
    (hc : Lower C) (hd : Upper D) (B : Box) {s : ℝ≥0} (hs : 0 < s) :
    panelLaw B (fun _ => s) (C ∩ disjoint D) ≤
      let μ := panelLaw B (fun _ : ι => s)
      (μ.prod μ) (Prod.fst ⁻¹' C ∩ D) := by
  let f := Fintype.equivFin ι
  let q : ι → Interval := fun i => ((f i).val*(s:ℝ),(f i).val*(s:ℝ)+s)
  have pos : 0 < (s:ℝ) := hs
  apply split_bound (q := q) hc hd
  · exact fun _ => lt_add_of_pos_right _ pos
  · have h (i j : ι) (hij : f i < f j) : (q i).2 ≤ (q j).1 := by
      have hle : (↑(f i).val:ℝ) + 1 ≤ (f j).val := by
        exact_mod_cast (show (f i).val + 1 ≤ (f j).val from hij)
      simpa [q,add_mul] using mul_le_mul_of_nonneg_right hle pos.le
    intro i j hij
    exact (lt_or_gt_of_ne (f.injective.ne hij)).imp (h i j) (h j i)
  · intro i
    simp [duration,q]

end Cylinder

end Coordinates

end Response

end
end KPZ
