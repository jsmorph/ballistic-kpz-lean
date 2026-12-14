module

public import KPZ.Hull.Basic

@[expose] public section

namespace KPZ.Hull

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests

variable {F : Filter ℕ} {C : ℕ → Setup} {P r t : ℕ} {c : Setup}
  {ε M u v : ℝ} {j : ℤ} {ω : Inputs}

theorem reflect_travel (h : Travel c P ω 0 (finish t j) u (c.square 0 r)) :
    Travel c P (flip ω) 0 (finish t (-j)) u (c.square 0 r) := by
  obtain ⟨q,p,hf,hq,hp⟩ := h
  have hh := hf.reflect
  rw [← c.junction_reflect,← c.junction_reflect] at hh
  refine ⟨_,_,hh,hq,?_⟩
  intro a ha
  have hx (b : Vertex) (hb : b ∈ c.square 0 r) : b.flip ∈ c.square 0 r :=
    (c.square_reflect 0 _ _).mpr hb
  rcases List.mem_cons.mp ha with rfl|ha
  · rw [show (0 : Point) = mirror 0 by rfl,c.node_reflect]
    exact hx _ (hp _ List.mem_cons_self)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact hx _ (hp _ (List.mem_cons_of_mem _ hb))

theorem reflected_uses {α : Type*} {g : Inputs → α} (hg : Uses (period c P t) g) :
    Uses (period c P t) (g ∘ Road.flip) :=
  fun _ _ he => hg _ _ fun _ hp => (agree_flip _ _ _).mpr (he _ hp)

def reflected (a : Strategy c P t r) : Strategy c P t r where
  j := fun ω => -a.j (flip ω)
  q := a.q ∘ Road.flip
  e := a.e ∘ Road.flip
  mj := (a.mj.comp (flip_law c.Λ).measurable).neg
  mq := a.mq.comp (flip_law c.Λ).measurable
  me := a.me.comp (flip_law c.Λ).measurable
  uj := (reflected_uses a.uj).comp Neg.neg
  uq := reflected_uses a.uq
  ue := fun _ _ he => a.ue _ _ (fun _ hp => (agree_flip _ _ _).mpr (he _ hp))
  iq := (flip_law _).integrable_comp_of_integrable a.iq
  ie := (flip_law _).integrable_comp_of_integrable a.ie
  nonneg := fun _ => a.nonneg _
  time := a.time
  bound := fun ω => by rw [abs_neg]; exact a.bound _
  path := fun ω => by simpa only [Road.flip_flip,Function.comp_apply] using reflect_travel (a.path (flip ω))

theorem Realizes.reflect {a : Strategy c P t r} (h : Realizes a (u,v) ε M) :
    Realizes (reflected a) (-u,v) ε M := by
  have hj : (reflected a).meanJ = -a.meanJ := by
    simp only [reflected,Strategy.meanJ,Int.cast_neg,integral_neg,flip_integral a.mj_real]
  have hq : (reflected a).meanQ = a.meanQ := flip_integral a.mq _
  have he : (reflected a).meanE = a.meanE := flip_integral a.me _
  refine ⟨?_,?_,hq.le.trans h.price,he.le.trans h.error⟩
  · intro t ht
    have hm : MeasurableSet {ω | t ≤ |a.q ω|} := by
      simpa only [Real.norm_eq_abs] using measurableSet_le (measurable_const (a := t)) a.mq.norm
    exact ((flip_law _).measureReal_preimage hm.nullMeasurableSet).le.trans (h.tail _ ht)
  rw [hj,neg_mul,neg_sub_neg,abs_sub_comm]
  exact h.velocity

theorem reflect (h : (u,v) ∈ attainable F C P) : (-u,v) ∈ attainable F C P := by
  intro ε he
  obtain ⟨t,r,M,ht,hM,h⟩ := h ε he
  refine ⟨t,r,M,ht,hM,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨a,ha⟩ := hn
  exact ⟨_,ha.reflect⟩

end
end KPZ.Hull
