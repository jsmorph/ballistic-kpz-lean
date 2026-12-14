module

public import KPZ.Local.Bounds

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road
open scoped Classical

variable {f : Frame} {Λ n m : ℕ} {a b : Point} {r : Rule f} {l t : Label f}
  {β : ℝ} {ω : Inputs} {u : Vertex}

local instance : Nonempty Vertex := ⟨.site 0 0⟩

def switchAt (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (t : Label f) (b : Point)
    (u : Vertex) (ω : Inputs) :=
  if l.Visits a ω u ∧ t.Visits b ω u then |GAt Λ r l a u ω-GAt Λ r t b u ω| else 0

def switchCost (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (t : Label f) (b : Point)
    (ω : Inputs) := ⨆ u, switchAt Λ r l a t b u ω

theorem switch_measurable (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point)
    (t : Label f) (b : Point) : Measurable (switchCost Λ r l a t b) :=
  Measurable.iSup fun u => Measurable.ite
    ((visits_measurable l a u).inter (visits_measurable t b u))
    (continuous_abs.measurable.comp ((GAt_regular _ _ _ _ _).meas.sub
      (GAt_regular _ _ _ _ _).meas)) measurable_const

theorem switch_nonneg (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point)
    (t : Label f) (b : Point) (ω : Inputs) : 0 ≤ switchCost Λ r l a t b ω :=
  Real.iSup_nonneg fun _ => by unfold switchAt; split <;> simp

theorem switch_bounded (h : Scale f n m) (Λ : ℕ) (r : Rule f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l a t b ω u, switchAt Λ r l a t b u ω ≤ C := by
  obtain ⟨D,hD,hd⟩ := correction_bounded h Λ r
  refine ⟨D+D,by positivity,fun l a t b ω u => ?_⟩
  rw [switchAt]
  split
  · rename_i he
    exact (abs_sub _ _).trans (add_le_add ((hd _ _ _).2 u he.1) ((hd _ _ _).2 u he.2))
  positivity

theorem switch_le (h : Scale f n m) (Λ : ℕ) (r : Rule f)
    (hl : l.Visits a ω u) (ht : t.Visits b ω u) :
    |GAt Λ r l a u ω-GAt Λ r t b u ω| ≤ switchCost Λ r l a t b ω := by
  obtain ⟨D,_,hd⟩ := switch_bounded h Λ r
  have hu : BddAbove (Set.range fun v => switchAt Λ r l a t b v ω) :=
    ⟨D,by rintro _ ⟨v,rfl⟩; exact hd _ _ _ _ _ v⟩
  exact (show |GAt Λ r l a u ω-GAt Λ r t b u ω| = switchAt Λ r l a t b u ω by
    rw [switchAt,ite_eq_left ⟨hl,ht⟩]).le.trans (le_ciSup hu u)

theorem switch_regular (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point)
    (t : Label f) (b : Point) : Regular Λ (switchCost Λ r l a t b) := by
  obtain ⟨D,_,hd⟩ := switch_bounded h Λ r
  have hm := switch_measurable Λ r l a t b
  refine ⟨hm,(integrable_const D).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (switch_nonneg _ _ _ _ _ _ _)]
  exact ciSup_le (hd _ _ _ _ _)

theorem switch_zero (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l t : Label f)
    (hb : b ∉ box f a 6) : switchCost Λ r l a t b = 0 := by
  funext ω
  apply le_antisymm _ (switch_nonneg _ _ _ _ _ _ _)
  refine ciSup_le fun u => ?_
  rw [switchAt,ite_eq_right (fun hh => hb (meeting_near h hh.1 hh.2))]

theorem switch_uses (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point)
    (t : Label f) (b : Point) : Uses (box f a 107) (switchCost Λ r l a t b) := by
  by_cases hb : b ∈ box f a 6
  · intro ω η he
    refine iSup_congr fun u => ?_
    have hx : box f a 101 ⊆ box f a 107 := box_mono h.drift.le (by decide)
    have hy : box f b 101 ⊆ box f a 107 := fun _ => box_add hb
    have hl : l.Visits a ω u = l.Visits a η u :=
      ((visits_uses h l a u).mono ((box_mono h.drift.le (by decide : 30 ≤ 101)).trans hx)) _ _ he
    have ht : t.Visits b ω u = t.Visits b η u :=
      ((visits_uses h t b u).mono ((box_mono h.drift.le (by decide : 30 ≤ 101)).trans hy)) _ _ he
    by_cases hh : l.Visits a ω u ∧ t.Visits b ω u
    · rw [switchAt,switchAt,← hl,← ht,ite_eq_left hh,ite_eq_left hh,
        (GAt_uses h Λ r l a hh.1.2.2).mono hx ω η he,
        (GAt_uses h Λ r t b hh.2.2.2).mono hy ω η he]
    rw [switchAt,switchAt,← hl,← ht,ite_eq_right hh,ite_eq_right hh]
  · rw [switch_zero h Λ r l t hb]
    exact fun _ _ _ => rfl

theorem switch_small (hΛ : 0 < Λ) (h : Scale f n m) (hr : r.mean Λ ≤ β)
    (hl : l.road.mean Λ ≤ β) (ht : t.road.mean Λ ≤ β) (a b : Point) :
    Small Λ (switchCost Λ r l a t b) (1085404*β) := by
  refine ⟨switch_regular h _ _ _ _ _ _,?_⟩
  by_cases hb : b ∈ box f a 6
  · have hv := variation_small hΛ h hb hr hl ht
    apply (integral_mono_ae (switch_regular h Λ r l a t b).int.abs hv.int.abs ?_).trans
    · exact hv.bound.trans (by norm_num)
    filter_upwards [variation_bound hΛ (layers_pos h) r l a t b] with ω hw
    rw [abs_of_nonneg (switch_nonneg _ _ _ _ _ _ _)]
    refine ciSup_le fun u => ?_
    rw [switchAt]
    split
    · rename_i hh
      have hu := hw u u hh.1 hh.2
      rw [sub_sub_sub_cancel_left,abs_sub_comm] at hu
      exact hu.trans (le_abs_self _)
    exact abs_nonneg _
  · rw [switch_zero h Λ r l t hb]
    simp
    linarith [r.mean_nonneg hΛ]

theorem switch_translate (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (t : Label f)
    (b c : Point) (ω : Inputs) :
    switchCost Λ r l (a+c) t (b+c) ω = switchCost Λ r l a t b (shift c ω) := by
  have hs : Function.Surjective (fun u : Vertex => u.shift c) := by
    intro u
    exact ⟨u.shift (-c),by cases u <;> simp [Vertex.shift]⟩
  rw [switchCost,← hs.iSup_comp]
  refine iSup_congr fun u => ?_
  simp only [switchAt,Label.visits_translate,GAt_translate]

theorem switch_reflect (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (t : Label f)
    (b : Point) (ω : Inputs) :
    switchCost Λ r l.flip (mirror a) t.flip (mirror b) (flip ω) = switchCost Λ r l a t b ω := by
  have hs : Function.Surjective Vertex.flip := by
    intro u
    exact ⟨u.flip,by cases u <;> simp [Vertex.flip]⟩
  rw [switchCost,← hs.iSup_comp]
  refine iSup_congr fun u => ?_
  simp only [switchAt,Label.visits_reflect,GAt_reflect]

theorem switch_comm (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (t : Label f)
    (b : Point) (ω : Inputs) : switchCost Λ r l a t b ω = switchCost Λ r t b l a ω := by
  refine iSup_congr fun u => ?_
  simp only [switchAt,and_comm,abs_sub_comm]

end
end KPZ.Local
