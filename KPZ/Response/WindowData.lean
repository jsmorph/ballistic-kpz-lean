module

public import KPZ.Response.FillTest
public import KPZ.Response.MeasurableExterior

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

/-- The cylinders and windows in (plex-regions).  The two windows are at
times ±height and have spatial radius gate. -/
structure Window where
  radius : ℕ
  height : ℕ
  width : ℕ
  gate : ℕ
  nested : height ≤ radius

def Window.box (w : Window) := cylinder w.radius w.width

def Window.hole (w : Window) := cylinder w.height w.width

theorem Window.subset (w : Window) : w.hole ⊆ w.box := by
  rintro ⟨m,x⟩ ⟨hl,hr,hx⟩
  have := w.nested
  exact ⟨by dsimp at *; omega,by dsimp at *; omega,hx⟩

def observed (e : Experiment) (N : ℝ≥0) (L : ℝ) (p : Sample) :=
  (e.truncatedX L p.1.1 (cuts N p),e.Y p.1.1 (cuts N p))

def WellCut (N : ℝ≥0) (w : Window) (p : Sample) : Prop :=
  fits N w.height p.1 →
    (frame N w.height p).Valid ∧ (frame N w.height p).slices = cuts N p

theorem wellCut_ae (N : ℝ≥0) (w : Window) : ∀ᵐ p ∂markedLaw N, WellCut N w p :=
  ((frame_valid N w.height).and (frame_slices N w.height)).mono fun _ hp h => ⟨hp.1 h,hp.2 h⟩

def Within (e : Experiment) (N : ℝ≥0) (L : ℝ) (w : Window) (p : Sample) : Prop :=
  fits N w.height p.1 ∧ e.Confined (frame N w.height p) p.1.1 w.gate w.width L

def Agree (e f : Experiment) (N : ℝ≥0) (w : Window) (p q : Sample) : Prop :=
  e.Exterior f (frame N w.height p) (frame N w.height q) p.1.1 (q.1.1-p.1.1) w.gate

theorem measurable_index {ι Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] {h : Ω → ι} (hh : Measurable h)
    (P : ι → Ω → Prop) (hp : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | P (h x) x} := by
  rw [show {x | P (h x) x} = ⋃ i, {x | h x = i} ∩ {x | P i x} by ext; simp]
  exact MeasurableSet.iUnion fun i => (measurableSet_eq_fun hh measurable_const).inter (hp i)

theorem within_measurable (e : Experiment) (N : ℝ≥0) (L : ℝ) (w : Window) :
    MeasurableSet {p | Within e N L w p} := by
  unfold Within
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ((fits_measurable N w.height).preimage measurable_fst) ?_
  exact measurable_index (h := fun p : Sample => p.1.1) measurable_fst.fst
    (fun z p => e.Confined (frame N w.height p) z w.gate w.width L)
    (fun z => (e.confined_measurable z w.gate w.width L).preimage (frame_measurable N _))

theorem agree_measurable (e f : Experiment) (N : ℝ≥0) (w : Window) :
    MeasurableSet {p : Points | Agree e f N w p.1 p.2} := by
  let index := fun p : Points => (p.1.1.1,p.2.1.1-p.1.1.1)
  let pair := fun p : Points => (frame N w.height p.1,frame N w.height p.2)
  have hi : Measurable index := measurable_fst.fst.fst.prodMk
    (measurable_snd.fst.fst.sub measurable_fst.fst.fst)
  have hp : Measurable pair :=
    ((frame_measurable N w.height).comp measurable_fst).prodMk
      ((frame_measurable N w.height).comp measurable_snd)
  let P := fun (v : ℤ × ℤ) (p : Points) =>
    e.Exterior f (pair p).1 (pair p).2 v.1 v.2 w.gate
  have hm (v : ℤ × ℤ) : MeasurableSet {p | P v p} :=
    (e.exterior_measurable f v.1 v.2 w.gate).preimage hp
  exact measurable_index hi P hm

variable {e f g : Experiment} {N : ℝ≥0} {L : ℝ} {w : Window} {p q u : Sample}

theorem Agree.refl (e : Experiment) (N : ℝ≥0) (w : Window) (p : Sample) :
    Agree e e N w p p := by
  unfold Agree
  rw [sub_self]
  exact Experiment.Exterior.refl _ _ _ _

theorem Agree.symm (h : Agree e f N w p q) : Agree f e N w q p := by
  simpa only [Agree,add_sub_cancel,neg_sub] using Experiment.Exterior.symm h

theorem Agree.trans (h : Agree e f N w p q) (h' : Agree f g N w q u) : Agree e g N w p u := by
  have hh := Experiment.Exterior.trans (u := u.1.1-q.1.1) (H := frame N w.height u) (g := g)
    h (by rw [add_sub_cancel]; exact h')
  rwa [show q.1.1-p.1.1+(u.1.1-q.1.1) = u.1.1-p.1.1 by ring] at hh

theorem Agree.observed_eq (h : Agree e f N w p q) (hp : WellCut N w p) (hq : WellCut N w q)
    (hL : 0 ≤ L) (hi : Set.EqOn p.2 q.2 w.hole)
    (he : Within e N L w p) (hf : Within f N L w q) : observed e N L p = observed f N L q := by
  have hh := Experiment.Exterior.weights h (hp he.1).1 (hq hf.1).1 hL
    (frame_interior N hi) he.2 (by rw [add_sub_cancel]; exact hf.2)
  rw [(hp he.1).2,(hq hf.1).2,add_sub_cancel] at hh
  exact Prod.ext hh.1 hh.2

end Coordinates

end Response

end
end KPZ
