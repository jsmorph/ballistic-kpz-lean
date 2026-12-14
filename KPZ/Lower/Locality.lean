module

public import KPZ.Lower.Measurable

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests

def pad (P : ℕ) := P+15504+nodeRadius P

def region (c : Setup) (P : ℕ) (S : Set Vertex) :=
  ⋃ v ∈ S, box c.f (c.base (c.tile v)) (pad P)

variable {J P : ℕ} {c : Setup} {a : Marked} {x z : Point} {ω η : Inputs}
  {v : Vertex} {s : Bool} {S V : Set Vertex} {h K e : ℝ}

theorem cut_transfer (h : c.Available P x ω a)
    (he : ∀ p ∈ box c.f (c.base x) (nodeRadius P), Agree ω η p) :
    c.Available P x η a := by
  rcases h with rfl|⟨s,ho,ht,ha⟩
  · exact .inl (c.junction_uses _ _ _ _ he)
  have hs := (c.selected_uses s x P).mono
    (box_mono c.drift.le (by unfold nodeRadius Junction.radius; omega :
      Junction.radius P ≤ nodeRadius P)) ω η he
  let y := c.selected s x P ω
  have hy : |c.row a.point-y.1| ≤ (P:ℤ) := by
    rw [show y.1 = x.1 from c.selected_time _ _ _ _]
    omega
  have hbox : box c.f (c.base y) (P+101) ⊆ box c.f (c.base x) (nodeRadius P) :=
    fun _ hp => box_mono c.drift.le (by unfold nodeRadius Junction.radius; omega :
      15500+(P+101) ≤ nodeRadius P) (box_add (c.selected_near _ _ _ _) hp)
  refine .inr ⟨s,?_,ht,?_⟩
  · rw [← hs]
    exact Eq.mp ((c.on_in_window s hy).mono
      ((box_mono c.drift.le (by omega : P+30 ≤ P+101)).trans hbox) ω η he) ho
  apply ha.trans
  rw [Setup.cut,Setup.cut,← hs,Setup.mark,Setup.mark]
  exact congrArg (Marked.mk a.point) ((c.value_uses s hy).mono hbox ω η he)

theorem transfer (hs : Spacing J P) (h : c.Available P x ω a) (ha : a.point ∈ S)
    (he : ∀ p ∈ region c P S, Agree ω η p) : c.Available P x η a := by
  obtain ⟨s,hr⟩ := h.ready hs
  have hy := c.arm_near (hr.arm (by have := hs.big; omega))
  rw [distance_symm] at hy
  apply cut_transfer h
  exact fun p hp => he p (Set.mem_iUnion₂.mpr ⟨a.point,ha,box_add (c.base_near.mpr hy) hp⟩)

theorem failure_transfer (hs : Spacing J P) (hw : failure c P h K e S ω)
    (he : ∀ p ∈ region c P S, Agree ω η p) : failure c P h K e S η := by
  obtain ⟨x,y,a,b,q,w,ha,hb,hf,hw,hq⟩ := hw
  refine ⟨x,y,a,b,q,w,transfer hs ha (hw _ List.mem_cons_self) he,
    transfer hs hb (hw _ hf.last) he,hf.transfer ?_,hw,hq⟩
  intro u hu
  exact he _ (Set.mem_iUnion₂.mpr ⟨u,hw _ hu,
    box_mono c.drift.le (by unfold pad; omega) (c.cell_tile u)⟩)

theorem failure_uses (c : Setup) (hs : Spacing J P) (h K e : ℝ) (S : Set Vertex) :
    Uses (region c P S) (failure c P h K e S) :=
  fun _ _ he => propext ⟨fun hw => failure_transfer hs hw he,
    fun hw => failure_transfer hs hw (fun p hp => ⟨(he p hp).1.symm,(he p hp).2.symm⟩)⟩

theorem region_disjoint (h : ∀ u ∈ S, ∀ v ∈ V,
    2*pad P < Lattice.distance (c.tile u) (c.tile v)) :
    Disjoint (region c P S) (region c P V) := by
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨u,hu,hp⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨v,hv,hq⟩ := Set.mem_iUnion₂.mp hq
  apply (h u hu v hv).not_ge
  rw [two_mul]
  exact c.base_near.mp (box_add hp (box_symm hq))

theorem available_shift (h : c.Available P x (shift (c.base z) ω) a) :
    c.Available P (x+z) ω (a.shift (c.base z)) := by
  rcases h with rfl|⟨s,ho,ht,ha⟩
  · exact .inl (c.junction_translate _ _ _ _).symm
  refine .inr ⟨s,?_,?_,?_⟩
  · rw [c.selected_translate]
    exact (c.on_translate _ _ _ _ _).mpr ho
  · simpa only [Marked.shift,c.row_shift,Prod.fst_add,add_sub_add_right_eq_sub] using ht
  change _ = c.cut P (x+z) s (a.point.shift (c.base z)) ω
  rw [Setup.cut,c.selected_translate,c.mark_translate]
  exact congrArg (fun d : Marked => d.shift (c.base z)) ha

end
end KPZ.Lower
