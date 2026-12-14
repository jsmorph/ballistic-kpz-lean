module

public import KPZ.Local.Transport

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Vertex

variable {f : Frame} {Λ n m : ℕ} {a b : Point} {l t : Label f} {ω : Inputs} {u : Vertex}

def cell : Vertex → Point
  | .site j x => (j,x)
  | .mid j x => (j,x)

theorem through_measurable (r : Route) (u : Vertex) :
    MeasurableSet {ω | Through (r.site ω) u} := by
  have h (i x : ℤ) : MeasurableSet {ω | r.site ω i = x} :=
    (measurableSet_singleton x).preimage (r.measurable i)
  cases u with
  | site => exact h _ _
  | mid j x =>
    exact ((h j x).inter (h (j+1) (x+1))).union ((h j (x+1)).inter (h (j+1) x))

theorem visits_measurable (l : Label f) (a : Point) (u : Vertex) :
    MeasurableSet {ω | l.Visits a ω u} :=
  (through_measurable _ _).inter (measurableSet_setOfPred.mpr measurable_const)

theorem visits_uses (h : Scale f n m) (l : Label f) (a : Point) (u : Vertex) :
    Uses (box f a 30) (fun ω => l.Visits a ω u) := by
  intro ω η he
  have hx (i : ℤ) (hi : a.1 ≤ i) (hi' : i ≤ a.1+f.layers) :
      (l.route a).site ω i = (l.route a).site η i :=
    (l.control_period h a i hi hi').1 ω η he
  apply propext
  simp only [Label.Visits]
  apply and_congr_left
  intro hu
  cases u with
  | site j x =>
    simp only [Vertex.height] at hu
    rw [Through,Through,hx j (by omega) (by omega)]
  | mid j x =>
    simp only [Vertex.height] at hu
    rw [Through,Through,hx j (by omega) (by omega),hx (j+1) (by omega) (by omega)]

theorem Label.tracks (l : Label f) (a : Point) (ω : Inputs) (i : ℤ) :
    |(((l.route a).site ω i):ℝ) - l.frame.line a i| ≤ f.radius := by
  have hf : l.frame.radius = f.radius := by unfold frame; split <;> rfl
  exact (l.rule.atPoint_tracks a ω i).trans_eq hf

theorem Label.site_bound (l : Label f) (h : Scale f n m) (a : Point) (ω : Inputs)
    {i : ℤ} (hi : a.1 ≤ i) (hi' : i ≤ a.1+f.layers) :
    |(l.route a).site ω i - a.2| ≤ 2*f.drift := by
  have hs : |l.frame.slope| = f.slope := by
    rcases l with ⟨_,_|_⟩ <;> simp [frame,Frame.flip,abs_of_nonneg h.speed]
  have hu : |(i:ℝ) - a.1| ≤ f.layers := by
    rw [← Int.cast_sub,← Int.cast_abs]
    exact_mod_cast (show |i-a.1| ≤ (f.layers:ℤ) by rw [abs_le]; omega)
  have hd : |l.frame.line a i - a.2| ≤ (f.drift:ℝ) := by
    rw [Frame.line,add_sub_cancel_right,abs_mul,hs,← h.winds]
    exact mul_le_mul_of_nonneg_left hu h.speed
  have hh : |(((l.route a).site ω i):ℝ)-(a.2:ℝ)| ≤ 2*f.drift :=
    (abs_sub_le _ (l.frame.line a i) _).trans
      ((add_le_add ((l.tracks _ _ _).trans h.radius) hd).trans_eq (two_mul _).symm)
  rw [← Int.cast_sub,← Int.cast_abs] at hh
  exact_mod_cast hh

theorem Label.Visits.cell_mem (hu : l.Visits a ω u) (h : Scale f n m) : cell u ∈ box f a 3 := by
  rcases hu with ⟨hu,hi,hi'⟩
  have hd := h.drift
  cases u with
  | site j x =>
    simp only [Vertex.height] at hi hi'
    have hh := l.site_bound h a ω (i := j) (by omega) (by omega)
    simp only [Through] at hu
    simp only [cell,box,Set.mem_ofPred_eq,Nat.cast_ofNat,abs_le] at hh ⊢
    omega
  | mid j x =>
    simp only [Vertex.height] at hi hi'
    have hh := l.site_bound h a ω (i := j) (by omega) (by omega)
    simp only [Through] at hu
    simp only [cell,box,Set.mem_ofPred_eq,Nat.cast_ofNat,abs_le] at hh ⊢
    omega

theorem meeting_near (h : Scale f n m) (hl : l.Visits a ω u) (ht : t.Visits b ω u) :
    b ∈ box f a 6 := box_add (hl.cell_mem h) (box_symm (ht.cell_mem h))

end
end KPZ.Local
