module

public import KPZ.Sharp.Output.Spend
public import KPZ.Sharp.Output.Walk

@[expose] public section

namespace KPZ.Sharp.Output

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower
open scoped Classical

scoped instance : MeasurableSpace (List Vertex) := ⊤
scoped instance : DiscreteMeasurableSpace (List Vertex) := ⟨fun _ => trivial⟩

structure Route (g : Grid) (c : Setup) (b : ℝ) where
  frame : FrameAt g c
  center : |b| ≤ 2
  groups : Groups c
  m : Inputs → Marked
  point : Measurable (fun ω => (m ω).point)
  uses : Uses (box c.f 0 1000) (fun ω => (m ω).point)
  value : Regular c.Λ (fun ω => (m ω).value)
  near : ∀ ω, |time c (m ω).point-b| ≤ 1/10
  single : ∀ ω, ∃ q, Spend g c b ω (m ω) (slotMark c m 1 ω) q

def Optimal (Λ : ℕ) (S : Set Vertex) (a d : Vertex) (z : Environment) (p : List Vertex) :=
  Permitted S a d p ∧ ∀ l, Permitted S a d l → walkPay Λ z a l ≤ walkPay Λ z a p

def best (Λ : ℕ) (S : Set Vertex) (a d : Vertex) (z : Environment) :=
  if h : ∃ p, Optimal Λ S a d z p then h.choose else []

theorem best_optimal (Λ : ℕ) (S : Set Vertex) (a d : Vertex) (z : Environment)
    (h : ∃ p, Permitted S a d p) : Optimal Λ S a d z (best Λ S a d z) := by
  let T := (walkPay Λ z a) '' {p | Permitted S a d p}
  have ht : T.Finite := (Walk.finite_rewards Λ z a d).subset (by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,hp.1.realize _ _⟩)
  have hn : T.Nonempty := (show {p | Permitted S a d p}.Nonempty from h).image _
  obtain ⟨p,hp,he⟩ := hn.csSup_mem ht
  have hx : ∃ p, Optimal Λ S a d z p := by
    refine ⟨p,hp,fun l hl => ?_⟩
    rw [he]
    exact le_csSup ht.bddAbove ⟨l,hl,rfl⟩
  rw [best,dite_eq_left hx]
  exact hx.choose_spec

def extendBits (S : Set Point) (F : S → Bool) : Environment :=
  fun i x => if h : (i,x) ∈ S then F ⟨(i,x),h⟩ else false

def bits (c : Setup) (ω : Inputs) := (view (box c.f 0 100000) ω).1

theorem bits_uses (c : Setup) : Uses (box c.f 0 100000) (bits c) :=
  fun _ _ h => funext fun p => (h _ p.property).1

namespace Route

variable {g : Grid} {c : Setup} {b : ℝ} (r : Route g c b) {ω η : Inputs}
  {i j : ℤ} {v : Vertex} {p : List Vertex} {q : ℝ}

def mark (ω : Inputs) (i : ℤ) := slotMark c r.m i ω

def stop (ω : Inputs) := r.mark ω (r.groups.size ω)

def path (ω : Inputs) := best c.Λ (corridor g c b) (r.m ω).point (r.stop ω).point
  (extendBits _ (bits c ω))

@[simp] theorem mark_zero (ω : Inputs) : r.mark ω 0 = r.m ω := slotMark_zero _ _ _

theorem mark_add (ω : Inputs) (i j : ℤ) :
    r.mark ω (i+j) = (r.mark (later c j ω) i).shift (slot c j) := slotMark_add _ _ _ _ _

theorem mark_time (ω : Inputs) (i : ℤ) : |time c (r.mark ω i).point-(b+i)| ≤ 1/10 := by
  rw [mark,slotMark,Marked.shift,slot_time,add_sub_add_right_eq_sub]
  exact r.near _

theorem mark_strict (ω : Inputs) : StrictMono (fun i => (r.mark ω i).point.height) := by
  intro i j h
  apply lt_of_not_ge
  intro he
  have h₁ := time_mono c (v := (r.mark ω j).point) (w := (r.mark ω i).point) he
  have h₂ := abs_le.mp (r.mark_time ω i)
  have h₃ := abs_le.mp (r.mark_time ω j)
  have h₄ : (i:ℝ)+1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt h
  linarith only [h₁,h₂,h₃,h₄]

theorem mark_measurable (i : ℤ) : Measurable (fun ω => (r.mark ω i).point) :=
  (measurable_of_countable (fun v : Vertex => v.shift (slot c i))).comp
    (r.point.comp (later_law c i).measurable)

theorem stop_measurable : Measurable (fun ω => (r.stop ω).point) :=
  measurable_choice (I := r.groups.size) (F := fun n ω => (r.mark ω n).point)
    r.groups.measurable_size (fun n => r.mark_measurable n)

theorem stop_uses : Uses (box c.f 0 100000) (fun ω => (r.stop ω).point) := by
  intro ω η h
  change (r.mark ω (r.groups.size ω)).point = (r.mark η (r.groups.size η)).point
  rw [r.groups.size_uses ω η h]
  have ht : |(r.groups.size η:ℤ)| ≤ (width:ℤ) := by
    rw [Int.abs_natCast]
    exact_mod_cast r.groups.bound _
  exact congrArg (fun v : Vertex => v.shift (slot c (r.groups.size η)))
    ((slot_near r.uses ht).mono (box_mono c.drift.le (by decide)) ω η h)

theorem path_uses : Uses (box c.f 0 100000) r.path := by
  intro ω η h
  have hx := r.uses.mono (box_mono c.drift.le (by decide)) ω η h
  have hy := r.stop_uses ω η h
  dsimp only at hx hy
  rw [path,path,hx,hy,bits_uses c ω η h]

theorem path_measurable : Measurable r.path := by
  let : Finite ↥(box c.f 0 100000) := (box_finite _ _ _).to_subtype
  exact (measurable_of_countable (fun u : Vertex × Vertex × (↥(box c.f 0 100000) → Bool) =>
    best c.Λ (corridor g c b) u.1 u.2.1 (extendBits _ u.2.2))).comp
      (r.point.prodMk (r.stop_measurable.prodMk (measurable_view _).fst))

end Route

end
end KPZ.Sharp.Output
