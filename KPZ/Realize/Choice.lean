module

public import KPZ.Realize.Theorem

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull
open scoped Classical

variable {c : Setup} {P T : ℕ} {j : ℤ} {u : ℝ} {S : Set Vertex} {ω η : Inputs}

def accepts (c : Setup) (P T : ℕ) (j : ℤ) (u : ℝ) (S : Set Vertex) (p : List Vertex)
    (ω : Inputs) : Prop :=
  Permitted S (c.node P 0 ω) (c.node P (finish T j) ω) p ∧ Tests.price c P T j p ω ≤ u

theorem accepts_iff {p : List Vertex} : accepts c P T j u S p ω ↔
    ∃ q, c.Follows ω (c.junction P 0 ω) (c.junction P (finish T j) ω) q p ∧ q ≤ u ∧
      ∀ v ∈ c.node P 0 ω::p, v ∈ S := by
  constructor
  · rintro ⟨hp,hq⟩
    exact ⟨_,⟨_,hp.1.realize _ _,rfl⟩,hq,hp.2⟩
  rintro ⟨q,hp,hq,hv⟩
  exact ⟨⟨hp.choose_spec.1.itinerary,hv⟩,hp.pay.le.trans hq⟩

theorem measurable_accepts (c : Setup) (P T : ℕ) (j : ℤ) (u : ℝ) (S : Set Vertex)
    (p : List Vertex) : Measurable (accepts c P T j u S p) :=
  ((measurable_of_countable (fun x : Vertex × Vertex => Permitted S x.1 x.2 p)).comp
    ((c.node_measurable P 0).prodMk (c.node_measurable P (finish T j)))).and
      (measurableSet_setOfPred.mp (measurableSet_le (measurable_price c P T j p) measurable_const))

theorem travel_iff : Travel c P ω 0 (finish T j) u S ↔ ∃ p, accepts c P T j u S p ω := by
  simp_rw [accepts_iff]
  exact exists_comm

theorem measurable_travel (c : Setup) (P T : ℕ) (j : ℤ) (u : ℝ) (S : Set Vertex) :
    Measurable (fun ω => Travel c P ω 0 (finish T j) u S) := by
  simp_rw [travel_iff]
  exact Measurable.exists (measurable_accepts _ _ _ _ _ _)

def domain (c : Setup) (P T : ℕ) (j : ℤ) (S : Set Vertex) :=
  slab c P T ∩ (box c.f (c.base 0) (nodeRadius P) ∪
    box c.f (c.base (finish T j)) (nodeRadius P) ∪ cell '' S)

theorem domain_initial : box c.f (c.base 0) (nodeRadius P) ⊆ domain c P T j S :=
  fun _ hp => ⟨(initial_region (T := T) (R := 0) hp).1,.inl (.inl hp)⟩

theorem domain_final : box c.f (c.base (finish T j)) (nodeRadius P) ⊆ domain c P T j S := by
  intro p hp
  refine ⟨?_,.inl (.inr hp)⟩
  have hx := abs_le.mp hp.1
  simp only [Setup.base,finish] at hx
  change -((nodeRadius P:ℤ)*c.f.layers) ≤ p.1 ∧ p.1 ≤ (T:ℤ)*c.f.layers+(nodeRadius P:ℤ)*c.f.layers
  have h : 0 ≤ (T:ℤ)*c.f.layers := by positivity
  omega

theorem accepts_transfer {p : List Vertex} (h : accepts c P T j u S p ω)
    (he : ∀ x ∈ domain c P T j S, Agree ω η x) : accepts c P T j u S p η := by
  obtain ⟨q,hp,hq,hv⟩ := accepts_iff.mp h
  have h₁ := c.junction_uses P 0 ω η (fun _ hx => he _ (domain_initial hx))
  have h₂ := c.junction_uses P (finish T j) ω η (fun _ hx => he _ (domain_final hx))
  have hn : c.node P 0 ω = c.node P 0 η := congrArg Marked.point h₁
  refine accepts_iff.mpr ⟨q,?_,hq,by rwa [← hn]⟩
  rw [← h₁,← h₂]
  refine hp.transfer (fun v hw => he _ ⟨?_,.inr ⟨v,hv _ hw,rfl⟩⟩)
  have hm : 31006 ≤ nodeRadius P := by unfold nodeRadius Junction.radius; omega
  have ha := domain_initial (T := T) (j := j) (S := S)
    (box_mono c.drift.le hm (c.node_near P 0 ω))
  have hb := domain_final (S := S) (box_mono c.drift.le hm (c.node_near P (finish T j) ω))
  obtain ⟨_,_,_,_,_,_,hl,hr⟩ := hp.choose_spec.1.split hw
  exact ⟨ha.1.1.trans (cell_mono hl.time),(cell_mono hr.time).trans hb.1.2⟩

theorem accepts_uses (c : Setup) (P T : ℕ) (j : ℤ) (u : ℝ) (S : Set Vertex) (p : List Vertex) :
    Uses (domain c P T j S) (accepts c P T j u S p) :=
  fun _ _ he => propext ⟨fun h => accepts_transfer h he,
    fun h => accepts_transfer h (fun x hx => ⟨(he x hx).1.symm,(he x hx).2.symm⟩)⟩

theorem travel_uses (c : Setup) (P T : ℕ) (j : ℤ) (u : ℝ) (S : Set Vertex) :
    Uses (domain c P T j S) (fun ω => Travel c P ω 0 (finish T j) u S) := by
  intro ω η he
  dsimp only
  rw [travel_iff,travel_iff]
  exact propext (exists_congr fun p => Iff.of_eq (accepts_uses _ _ _ _ _ _ p ω η he))

def paths : ℕ → List Vertex := (exists_surjective_nat (List Vertex)).choose

theorem paths_onto : Function.Surjective paths := (exists_surjective_nat (List Vertex)).choose_spec

def option (c : Setup) (P T : ℕ) (j : ℤ) (u : ℝ) (S : Set Vertex) (ω : Inputs) (i : ℕ) :=
  accepts c P T j u S (paths i) ω ∨ ¬ Travel c P ω 0 (finish T j) u S

theorem option_exists (c : Setup) (P T : ℕ) (j : ℤ) (u : ℝ) (S : Set Vertex) (ω : Inputs) :
    ∃ i, option c P T j u S ω i := by
  by_cases h : Travel c P ω 0 (finish T j) u S
  · obtain ⟨p,hp⟩ := travel_iff.mp h
    obtain ⟨i,rfl⟩ := paths_onto p
    exact ⟨i,.inl hp⟩
  exact ⟨0,.inr h⟩

def choose (c : Setup) (P T : ℕ) (j : ℤ) (u : ℝ) (S : Set Vertex) (ω : Inputs) :=
  Nat.find (option_exists c P T j u S ω)

theorem choose_measurable (c : Setup) (P T : ℕ) (j : ℤ) (u : ℝ) (S : Set Vertex) :
    Measurable (choose c P T j u S) :=
  measurable_find (option_exists _ _ _ _ _ _) (fun _ => measurableSet_setOfPred.mpr
    ((measurable_accepts _ _ _ _ _ _ _).or (measurable_travel _ _ _ _ _ _).not))

theorem choose_uses (c : Setup) (P T : ℕ) (j : ℤ) (u : ℝ) (S : Set Vertex) :
    Uses (domain c P T j S) (choose c P T j u S) := by
  intro ω η he
  have h : option c P T j u S ω = option c P T j u S η := by
    funext i
    rw [option,option,accepts_uses _ _ _ _ _ _ _ ω η he]
    exact congrArg (_ ∨ ¬ ·) (travel_uses _ _ _ _ _ _ ω η he)
  apply le_antisymm
  · apply Nat.find_min'
    rw [h]
    exact Nat.find_spec (option_exists _ _ _ _ _ _ _)
  apply Nat.find_min'
  rw [← h]
  exact Nat.find_spec (option_exists _ _ _ _ _ _ _)

theorem choose_spec (h : Travel c P ω 0 (finish T j) u S) :
    accepts c P T j u S (paths (choose c P T j u S ω)) ω :=
  (Nat.find_spec (option_exists c P T j u S ω)).resolve_right (not_not.mpr h)

end
end KPZ.Realize
