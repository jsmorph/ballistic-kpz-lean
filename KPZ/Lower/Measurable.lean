module

public import KPZ.Lower.Probability

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests

abbrev Candidate := Option (Bool × Vertex)

def read (c : Setup) (P : ℕ) (z : Point) : Candidate → Inputs → Marked
  | none => c.junction P z
  | some (s,v) => c.cut P z s v

def enabled (c : Setup) (P : ℕ) (z : Point) : Candidate → Inputs → Prop
  | none => fun _ => True
  | some (s,v) => fun ω =>
    c.On s (c.selected s z P ω) ω v ∧ 3*|c.row v-z.1| ≤ (P:ℤ)

variable {c : Setup} {P : ℕ} {x y : Point} {a b : Marked} {ω : Inputs}
  {S : Set Vertex} {h K e : ℝ}

theorem available_iff : c.Available P x ω a ↔
    ∃ i, enabled c P x i ω ∧ a = read c P x i ω := by
  constructor
  · rintro (rfl|⟨s,h₁,h₂,he⟩)
    · exact ⟨none,trivial,rfl⟩
    exact ⟨some (s,a.point),⟨h₁,h₂⟩,he⟩
  rintro ⟨_|⟨s,v⟩,hi,rfl⟩
  · exact .inl rfl
  exact .inr ⟨s,hi.1,hi.2,rfl⟩

theorem measurable_point (c : Setup) (P : ℕ) (z : Point) (i : Candidate) :
    Measurable (fun ω => (read c P z i ω).point) := by
  rcases i with _|⟨s,v⟩
  · exact c.node_measurable _ _
  exact measurable_const (a := v)

theorem measurable_value (c : Setup) (P : ℕ) (z : Point) (i : Candidate) :
    Measurable (fun ω => (read c P z i ω).value) := by
  rcases i with _|⟨s,v⟩
  · exact c.nodeValue_measurable _ _
  exact measurable_choice (F := fun x => c.value s x v)
    (c.selected_measurable s z P) (fun _ => (c.value_regular _ _ _).meas)

theorem measurable_enabled (c : Setup) (P : ℕ) (z : Point) (i : Candidate) :
    Measurable (enabled c P z i) := by
  rcases i with _|⟨s,v⟩
  · exact measurable_const
  exact (measurable_choice (F := fun x ω => c.On s x ω v)
    (c.selected_measurable s z P) (fun x => c.on_measurable s x v)).and measurable_const

def beats (c : Setup) (h K e : ℝ) (S : Set Vertex) (a b : Marked) (w : List Vertex)
    (ω : Inputs) : Prop :=
  Permitted S a.point b.point w ∧ c.cost a b (walkPay c.Λ ω.1 a.point w) <
    line h K (c.tile b.point)-line h K (c.tile a.point)-e

theorem failure_iff : failure c P h K e S ω ↔
    ∃ (x y : Point) (i j : Candidate) (w : List Vertex),
      enabled c P x i ω ∧ enabled c P y j ω ∧
      beats c h K e S (read c P x i ω) (read c P y j ω) w ω := by
  constructor
  · rintro ⟨x,y,a,b,q,w,ha,hb,hf,hw,hq⟩
    obtain ⟨i,hi,rfl⟩ := available_iff.mp ha
    obtain ⟨j,hj,rfl⟩ := available_iff.mp hb
    exact ⟨x,y,i,j,w,hi,hj,⟨hf.choose_spec.1.itinerary,hw⟩,hf.pay.trans_lt hq⟩
  rintro ⟨x,y,i,j,w,hi,hj,⟨hw,hv⟩,hq⟩
  exact ⟨x,y,_,_,_,w,available_iff.mpr ⟨i,hi,rfl⟩,available_iff.mpr ⟨j,hj,rfl⟩,
    ⟨_,hw.realize _ _,rfl⟩,hv,hq⟩

theorem failure_measurable (c : Setup) (P : ℕ) (h K e : ℝ) (S : Set Vertex) :
    Measurable (failure c P h K e S) := by
  change Measurable (fun ω => failure c P h K e S ω)
  simp_rw [failure_iff]
  refine Measurable.exists fun x => Measurable.exists fun y => Measurable.exists fun i =>
    Measurable.exists fun j => Measurable.exists fun w =>
    (measurable_enabled _ _ _ _).and ((measurable_enabled _ _ _ _).and ?_)
  let A := read c P x i
  let B := read c P y j
  have ha := measurable_point c P x i
  have hb := measurable_point c P y j
  have hm : Measurable (fun ω => Permitted S (A ω).point (B ω).point w) :=
    (measurable_of_countable (fun p : Vertex × Vertex => Permitted S p.1 p.2 w)).comp
      (ha.prodMk hb)
  have ht := measurable_of_countable (fun u => line h K (c.tile u))
  exact hm.and ((measurable_cost c (A := A) (B := B) w ha hb (measurable_value _ _ _ _)
    (measurable_value _ _ _ _)).lt (((ht.comp hb).sub (ht.comp ha)).sub measurable_const))

end
end KPZ.Lower
