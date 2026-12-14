module

public import KPZ.Tests.Basic

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction
open scoped Classical

def permitted (c : Setup) (P T R : ℕ) (j : ℤ) (p : List Vertex) (ω : Inputs) :=
  Permitted (c.square 0 (R*T)) (c.node P 0 ω) (c.node P (finish T j) ω) p

def price (c : Setup) (P T : ℕ) (j : ℤ) (p : List Vertex) (ω : Inputs) :=
  c.cost (c.junction P 0 ω) (c.junction P (finish T j) ω)
    (walkPay c.Λ ω.1 (c.node P 0 ω) p)

variable {c : Setup} {P T R : ℕ} {S : Set ℤ} {ω : Inputs} {q h : ℝ} {j : ℤ}

theorem feasible_iff : Feasible c P T R ω j q ↔ |j| ≤ (R:ℤ)*T ∧
    ∃ p, permitted c P T R j p ω ∧ price c P T j p ω = q := by
  constructor
  · rintro ⟨hj,p,hp,hv⟩
    exact ⟨hj,p,⟨hp.choose_spec.1.itinerary,hv⟩,hp.pay⟩
  rintro ⟨hj,p,hp,rfl⟩
  exact ⟨hj,p,⟨_,hp.1.realize _ _,rfl⟩,hp.2⟩

theorem measurable_permitted (c : Setup) (P T R : ℕ) (j : ℤ) (p : List Vertex) :
    Measurable (permitted c P T R j p) :=
  (measurable_of_countable
    (fun x : Vertex × Vertex => Permitted (c.square 0 (R*T)) x.1 x.2 p)).comp
      ((c.node_measurable P 0).prodMk (c.node_measurable P (finish T j)))

theorem measurable_cost (c : Setup) {A B : Inputs → Marked} (p : List Vertex)
    (ha : Measurable (fun ω => (A ω).point)) (hb : Measurable (fun ω => (B ω).point))
    (ha' : Measurable (fun ω => (A ω).value)) (hb' : Measurable (fun ω => (B ω).value)) :
    Measurable (fun ω => c.cost (A ω) (B ω) (walkPay c.Λ ω.1 (A ω).point p)) := by
  have hw : Measurable (fun ω => walkPay c.Λ ω.1 (A ω).point p) :=
    measurable_choice (I := fun ω => (A ω).point) (F := fun u ω => walkPay c.Λ ω.1 u p) ha
      (fun u => (measurable_walkPay _ u p).comp measurable_fst)
  have hd : Measurable (fun ω => duration c.Λ (A ω).point (B ω).point) :=
    (measurable_of_countable (fun x : Vertex × Vertex => duration c.Λ x.1 x.2)).comp
      (ha.prodMk hb)
  exact (((((measurable_const.mul hd).sub hw).div_const _).sub hb').add ha')

theorem measurable_price (c : Setup) (P T : ℕ) (j : ℤ) (p : List Vertex) :
    Measurable (price c P T j p) :=
  measurable_cost c (A := c.junction P 0) (B := c.junction P (finish T j)) p
    (c.node_measurable _ _) (c.node_measurable _ _)
    (c.nodeValue_measurable _ _) (c.nodeValue_measurable _ _)

theorem measurable_feasible (c : Setup) (P T R : ℕ) (j : ℤ) {q : Inputs → ℝ}
    (hq : Measurable q) : Measurable (fun ω => Feasible c P T R ω j (q ω)) := by
  simp_rw [feasible_iff]
  exact measurable_const.and (Measurable.exists fun p =>
    (measurable_permitted c P T R j p).and ((measurable_price c P T j p).eq hq))

theorem Allowed.lt_value (ha : Allowed c P T R S) {r : ℝ} :
    r < value c P T R S h ω ↔ ∃ j ∈ S, |j| ≤ (R:ℤ)*T ∧
      ∃ p, permitted c P T R j p ω ∧ r < h*j-price c P T j p ω := by
  constructor
  · intro hr
    obtain ⟨j,hj,hq⟩ := ha.value_mem h ω
    obtain ⟨hx,p,hp,he⟩ := feasible_iff.mp hq
    exact ⟨j,hj,hx,p,hp,by rwa [he,sub_sub_cancel]⟩
  rintro ⟨j,hj,hx,p,hp,hr⟩
  exact hr.trans_le ((feasible_iff.mpr ⟨hx,p,hp,rfl⟩).le_value hj h)

theorem Allowed.measurable (ha : Allowed c P T R S) (h : ℝ) :
    Measurable (value c P T R S h) := by
  refine measurable_of_Ioi fun r => measurableSet_setOfPred.mpr ?_
  change Measurable (fun ω => r < value c P T R S h ω)
  simp_rw [ha.lt_value]
  exact Measurable.exists fun j => measurable_const.and (measurable_const.and
    (Measurable.exists fun p => (measurable_permitted c P T R j p).and
      (measurable_const.lt (measurable_const.sub (measurable_price c P T j p)))))

abbrev Index (T R : ℕ) := Fin (2*R*T+1)

def delta (T R : ℕ) (i : Index T R) : ℤ := i.val - (R:ℤ)*T

theorem delta_surj (hj : |j| ≤ (R:ℤ)*T) : ∃ i, delta T R i = j := by
  have hm : ((2*R*T:ℕ):ℤ) = 2*((R:ℤ)*T) := by push_cast; ring
  rw [abs_le] at hj
  exact ⟨⟨(j+(R:ℤ)*T).toNat,by omega⟩,by simp only [delta]; omega⟩

def winner (c : Setup) (P T R : ℕ) (S : Set ℤ) (h : ℝ) (ω : Inputs) (j : ℤ) :=
  j ∈ S ∧ Feasible c P T R ω j (h*j-value c P T R S h ω)

def chooseJ (c : Setup) (P T R : ℕ) (S : Set ℤ) (h : ℝ) (ω : Inputs) :=
  delta T R (first (fun i => winner c P T R S h ω (delta T R i)))

def chooseQ (c : Setup) (P T R : ℕ) (S : Set ℤ) (h : ℝ) (ω : Inputs) :=
  h*chooseJ c P T R S h ω - value c P T R S h ω

theorem Allowed.chosen (ha : Allowed c P T R S) (h : ℝ) (ω : Inputs) :
    chooseJ c P T R S h ω ∈ S ∧
      Feasible c P T R ω (chooseJ c P T R S h ω) (chooseQ c P T R S h ω) := by
  obtain ⟨j,hj,hq⟩ := ha.value_mem h ω
  obtain ⟨i,hi⟩ := delta_surj hq.1
  exact first_spec (p := fun i => winner c P T R S h ω (delta T R i))
    ⟨i,by rw [hi]; exact ⟨hj,hq⟩⟩

theorem Allowed.measurable_j (ha : Allowed c P T R S) (h : ℝ) :
    Measurable (chooseJ c P T R S h) := by
  have hm : Measurable (fun ω i => winner c P T R S h ω (delta T R i)) :=
    Measurable.of_eval fun i => measurable_const.and
      (measurable_feasible c P T R _ (measurable_const.sub (ha.measurable h)))
  exact (measurable_of_countable (delta T R)).comp ((measurable_of_countable first).comp hm)

theorem Allowed.measurable_q (ha : Allowed c P T R S) (h : ℝ) :
    Measurable (chooseQ c P T R S h) :=
  (measurable_const.mul ((measurable_of_countable (fun j : ℤ => (j:ℝ))).comp
    (ha.measurable_j h))).sub (ha.measurable h)

end
end KPZ.Tests
