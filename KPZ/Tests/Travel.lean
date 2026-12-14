module

public import KPZ.Tests.Adaptive

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

def Travel (c : Setup) (P : ℕ) (ω : Inputs) (x y : Point) (u : ℝ) (S : Set Vertex) : Prop :=
  ∃ q p, c.Follows ω (c.junction P x ω) (c.junction P y ω) q p ∧ q ≤ u ∧
    ∀ a ∈ c.node P x ω::p, a ∈ S

variable {c : Setup} {P J T R D : ℕ} {ω : Inputs} {x y z : Point} {u v : ℝ}
  {A B : Set Vertex} {j : ℤ}

theorem square_add (c : Setup) (h : Lattice.distance z x ≤ R) :
    c.square x D ⊆ c.square z (R+D) := by
  intro a ha
  have hx := c.base_near.mpr h
  simp only [Setup.square,box,Set.mem_ofPred_eq,abs_le,Nat.cast_add,mul_assoc,add_mul] at ha hx ⊢
  omega

theorem finish_add (m n : ℕ) (i j : ℤ) :
    finish (m+n) (i+j) = finish n j + finish m i := by
  ext <;> simp [finish,add_comm]

theorem finish_near {t r : ℕ} (ht : t ≤ r) (hj : |j| ≤ (r:ℤ)) :
    Lattice.distance 0 (finish t j) ≤ r := by
  simpa [distance_bounds,finish] using And.intro ht hj

namespace Travel

theorem of_linked (h : c.Linked ω (c.junction P x ω) (c.junction P y ω) u A) :
    Travel c P ω x y u A := by
  obtain ⟨q,p,hf,hq,hp⟩ := h
  exact ⟨q,p,hf,(le_abs_self _).trans hq,hp⟩

theorem wait (c : Setup) (P : ℕ) (ω : Inputs) (x : Point) (h : c.node P x ω ∈ A) :
    Travel c P ω x x 0 A :=
  of_linked (Setup.Linked.wait c ω h)

theorem mono (h : Travel c P ω x y u A) (hu : u ≤ v) (hs : A ⊆ B) :
    Travel c P ω x y v B := by
  obtain ⟨q,p,hf,hq,hp⟩ := h
  exact ⟨q,p,hf,hq.trans hu,fun _ hv => hs (hp _ hv)⟩

theorem append (h : Travel c P ω x y u A) (k : Travel c P ω y z v A) :
    Travel c P ω x z (u+v) A := by
  obtain ⟨q,p,hf,hq,hp⟩ := h
  obtain ⟨q',p',hf',hq',hp'⟩ := k
  refine ⟨_,_,hf.append hf',add_le_add hq hq',?_⟩
  intro a ha
  simp only [List.mem_cons,List.mem_append] at ha
  rcases ha with rfl|ha|ha
  · exact hp _ List.mem_cons_self
  · exact hp _ (List.mem_cons_of_mem _ ha)
  exact hp' _ (List.mem_cons_of_mem _ ha)

theorem translate (h : Travel c P (shift (c.base z) ω) x y u A)
    (hs : ∀ a ∈ A, a.shift (c.base z) ∈ B) : Travel c P ω (x+z) (y+z) u B := by
  obtain ⟨q,p,hf,hq,hp⟩ := h
  refine ⟨q,p.map (fun a => a.shift (c.base z)),?_,hq,?_⟩
  · rw [c.junction_translate,c.junction_translate]
    exact hf.shift
  intro a ha
  rw [c.node_translate] at ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact hs _ (hp _ List.mem_cons_self)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact hs _ (hp _ (List.mem_cons_of_mem _ hb))

theorem move (h : Travel c P (shift (c.base z) ω) 0 y u (c.square 0 D)) :
    Travel c P ω z (y+z) u (c.square z D) := by
  simpa only [zero_add] using h.translate (B := c.square (0+z) D)
    (fun a ha => (c.square_shift 0 z D a).mpr ha)

end Travel

theorem Feasible.travel (h : Feasible c P T R ω j u) :
    Travel c P ω 0 (finish T j) u (c.square 0 (R*T)) := by
  obtain ⟨_,p,hp,hv⟩ := h
  exact ⟨_,_,hp,le_rfl,hv⟩

theorem buffer_travel (c : Setup) (hs : Spacing J P) (T : ℕ) (j : ℤ) (ω : Inputs) :
    Travel c P ω (finish T j) (finish (T+buffer P) j) (c.localBudget P (buffer P) (finish T j) ω)
      (c.square (finish T j) (2*buffer P)) := by
  apply Travel.of_linked
  apply c.in_square hs (buffer_wide _)
  · simp [Cone,past]
  · simp [Cone,future,finish]
  have := hs.wide
  have := buffer_wide P
  simp only [Slow,finish,Nat.cast_add,sub_self,abs_zero]
  omega

def reach (P T R : ℕ) := R*T+T+2*buffer P

theorem Policy.trial (a : Policy c P T R) (hs : Spacing J P) (ω : Inputs) :
    Travel c P ω 0 (finish (T+buffer P) (a.j ω)) (a.q ω+a.extra ω)
      (c.square 0 (reach P T R)) := by
  have hh : Lattice.distance 0 (finish T (a.j ω)) ≤ R*T+T := by
    apply finish_near (by omega)
    have h := (a.valid ω).1
    rw [Nat.cast_add,Nat.cast_mul]
    omega
  exact ((a.valid ω).travel.mono le_rfl (Setup.square_mono (by unfold reach; omega))).append
    ((buffer_travel c hs T _ ω).mono le_rfl (square_add c hh))

end
end KPZ.Tests
