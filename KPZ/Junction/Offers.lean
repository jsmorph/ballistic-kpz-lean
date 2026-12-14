module

public import KPZ.Junction.Connections
public import KPZ.Penalty.ShiftWalk

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local
open scoped Classical

def Permitted (S : Set Vertex) (a b : Vertex) (p : List Vertex) : Prop :=
  Itinerary a b p ∧ ∀ u ∈ a::p, u ∈ S

theorem walkPay_eq {ω η : Inputs} {a : Vertex} {p : List Vertex} (Λ : ℕ)
    (h : ∀ u ∈ a::p, Agree ω η (cell u)) : walkPay Λ ω.1 a p = walkPay Λ η.1 a p := by
  induction p generalizing a with
  | nil => rfl
  | cons b p ih =>
    have hx := (h a List.mem_cons_self).1
    rw [walkPay,walkPay,ih (a := b) (fun _ hu => h _ (List.mem_cons_of_mem _ hu))]
    cases a <;> cases b <;> simp only [cell,arcPay,pay] at hx ⊢ <;> rw [hx]

namespace Setup

variable {c : Setup} {ω η : Inputs} {a b : Marked} {q : ℝ} {p : List Vertex}
  {S : Set Vertex}

theorem Follows.pay (h : c.Follows ω a b q p) :
    c.cost a b (walkPay c.Λ ω.1 a.point p) = q := by
  obtain ⟨r,hr,hq⟩ := h
  rw [hr.pay_eq,hq]

theorem Follows.transfer (h : c.Follows ω a b q p)
    (he : ∀ u ∈ a.point::p, Agree ω η (cell u)) : c.Follows η a b q p := by
  have hx := h.pay
  obtain ⟨r,hr,_⟩ := h
  exact ⟨_,hr.replace _ _,by rw [← walkPay_eq c.Λ he]; exact hx⟩

theorem Follows.shift {x : Point} (h : c.Follows (Road.shift x ω) a b q p) :
    c.Follows ω (a.shift x) (b.shift x) q (p.map fun u => u.shift x) := by
  obtain ⟨r,hr,rfl⟩ := h
  refine ⟨r,Walk.shift (x := x) hr,?_⟩
  simp only [cost,corrected,Marked.shift,charge_shift]

theorem Follows.unshift (h : c.Follows ω a b q p) (x : Point) :
    c.Follows (Road.shift x ω) (a.shift (-x)) (b.shift (-x)) q (p.map fun u => u.shift (-x)) := by
  obtain ⟨r,hr,rfl⟩ := h
  refine ⟨r,hr.unshift x,?_⟩
  simp only [cost,corrected,Marked.shift,charge_shift]

theorem Follows.reflect (h : c.Follows ω a b q p) :
    c.Follows (flip ω) a.reflect b.reflect q (p.map Vertex.flip) := by
  obtain ⟨r,hr,rfl⟩ := h
  refine ⟨r,hr.flip,?_⟩
  simp only [cost,corrected,Marked.reflect,charge_flip]

def offers (c : Setup) (S : Set Vertex) (a b : Marked) (ω : Inputs) : Set ℝ :=
  {x | ∃ p, c.Follows ω a b (-x) p ∧ ∀ u ∈ a.point::p, u ∈ S}

def savingAt (c : Setup) (S : Set Vertex) (a b : Marked) (ω : Inputs) :=
  sSup (insert 0 (c.offers S a b ω))

theorem offers_finite (c : Setup) (S : Set Vertex) (a b : Marked) (ω : Inputs) :
    (c.offers S a b ω).Finite := by
  apply ((Walk.finite_rewards c.Λ ω.1 a.point b.point).image (fun r => -c.cost a b r)).subset
  rintro x ⟨p,⟨r,hr,he⟩,_⟩
  exact ⟨r,⟨p,hr⟩,by simp [he]⟩

theorem savingAt_mem (c : Setup) (S : Set Vertex) (a b : Marked) (ω : Inputs) :
    c.savingAt S a b ω ∈ insert 0 (c.offers S a b ω) :=
  (Set.insert_nonempty _ _).csSup_mem ((c.offers_finite S a b ω).insert 0)

theorem savingAt_nonneg (c : Setup) (S : Set Vertex) (a b : Marked) (ω : Inputs) :
    0 ≤ c.savingAt S a b ω :=
  le_csSup ((c.offers_finite S a b ω).insert 0).bddAbove (Set.mem_insert _ _)

theorem savingAt_le {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ q p, c.Follows ω a b q p → (∀ u ∈ a.point::p, u ∈ S) → -q ≤ t) :
    c.savingAt S a b ω ≤ t := by
  rcases c.savingAt_mem S a b ω with he|⟨p,hp,hp'⟩
  · exact le_trans (le_of_eq he) ht
  exact (neg_neg _).symm.le.trans (h _ _ hp hp')

theorem Follows.saving (h : c.Follows ω a b q p) (hs : ∀ u ∈ a.point::p, u ∈ S) :
    -q ≤ c.savingAt S a b ω :=
  le_csSup ((c.offers_finite S a b ω).insert 0).bddAbove
    (Set.mem_insert_of_mem 0 ⟨p,by rw [neg_neg]; exact h,hs⟩)

theorem savingAt_positive (h : 0 < c.savingAt S a b ω) :
    ∃ p, c.Follows ω a b (-(c.savingAt S a b ω)) p ∧ ∀ u ∈ a.point::p, u ∈ S := by
  rcases c.savingAt_mem S a b ω with he|he
  · exact (h.ne' he).elim
  exact he

theorem savingAt_eq (c : Setup) (S : Set Vertex) (a b : Marked) (ω : Inputs) :
    c.savingAt S a b ω = ⨆ p : List Vertex, if Permitted S a.point b.point p then
      max 0 (-c.cost a b (walkPay c.Λ ω.1 a.point p)) else 0 := by
  let F : List Vertex → ℝ := fun p => if Permitted S a.point b.point p then
    max 0 (-c.cost a b (walkPay c.Λ ω.1 a.point p)) else 0
  have h₁ (p : List Vertex) : 0 ≤ F p := by unfold F; split <;> simp
  have h₂ (p : List Vertex) : F p ≤ c.savingAt S a b ω := by
    unfold F
    split
    · rename_i he
      have hw : c.Follows ω a b (c.cost a b (walkPay c.Λ ω.1 a.point p)) p :=
        ⟨_,he.1.realize _ _,rfl⟩
      exact max_le (c.savingAt_nonneg _ _ _ _) (hw.saving he.2)
    exact c.savingAt_nonneg _ _ _ _
  have hb : BddAbove (Set.range F) := ⟨_,Set.forall_mem_range.mpr h₂⟩
  refine le_antisymm (savingAt_le (Real.iSup_nonneg h₁) ?_) (ciSup_le h₂)
  intro q p hp hs
  apply le_trans _ (le_ciSup hb p)
  have he : Permitted S a.point b.point p := ⟨hp.choose_spec.1.itinerary,hs⟩
  simp [F,he,hp.pay]

end Setup

end
end KPZ.Junction
