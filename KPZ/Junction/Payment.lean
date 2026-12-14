module

public import KPZ.Junction.Basic

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

def neighbors := marks 6 ×ˢ marks 6

def periodBound : ℝ := 120601 + neighbors.card * 1085404

def totalBound (P : ℕ) : ℝ := (marks P).card * periodBound

theorem totalBound_nonneg (P : ℕ) : 0 ≤ totalBound P := by
  unfold totalBound periodBound
  positivity

theorem neighbor_offset (s : Bool) {z y : Point} (h : Lattice.distance z y ≤ 6) :
    ∃ p ∈ neighbors, z + orient s p = y := by
  rw [distance_bounds] at h
  refine ⟨orient s (y-z),?_,by rw [orient_twice,add_sub_cancel]⟩
  rw [neighbors,Finset.mem_product,mem_marks,mem_marks,orient_time,orient_abs]
  exact h

namespace Setup

variable (c : Setup)

def toll (s : Bool) (z p : Point) :=
  switchCost c.Λ c.r (c.label s) (c.base z) (c.label (!s)) (c.base (z+orient s p))

def payment (s : Bool) (z : Point) (ω : Inputs) :=
  |bill c.Λ c.r (c.label s) (c.base z) ω| + ∑ p ∈ neighbors, c.toll s z p ω

def total (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) :=
  (∑ i ∈ marks P, c.payment s (advance s z i) ω) / c.β

theorem toll_nonneg (s : Bool) (z p : Point) (ω : Inputs) : 0 ≤ c.toll s z p ω :=
  switch_nonneg _ _ _ _ _ _ _

theorem payment_nonneg (s : Bool) (z : Point) (ω : Inputs) : 0 ≤ c.payment s z ω :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => c.toll_nonneg _ _ _ _)

theorem total_nonneg (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) : 0 ≤ c.total s z P ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ => c.payment_nonneg _ _ _) c.positive.le

theorem payment_mean (s : Bool) (z : Point) : Small c.Λ (c.payment s z) (periodBound*c.β) := by
  have ht := Small.sum neighbors (c.toll s z) (Λ := c.Λ) (β := 1085404*c.β)
    (fun _ _ => switch_small (l := c.label s) (t := c.label (!s))
      c.valid c.scale c.mean c.mean c.mean _ _)
  have hb := (bill_small (l := c.label s) c.valid c.scale c.mean c.mean (c.base z)).abs
  exact (hb.add ht).mono (le_of_eq (by unfold periodBound; ring))

theorem total_mean (s : Bool) (z : Point) (P : ℕ) :
    Small c.Λ (c.total s z P) (totalBound P) := by
  have ht := Small.sum (marks P) (fun k => c.payment s (advance s z k))
    (fun _ _ => c.payment_mean _ _)
  exact (ht.div c.positive).mono (le_of_eq (by
    rw [totalBound,← mul_assoc,mul_div_cancel_right₀ _ c.positive.ne']))

theorem payment_uses (s : Bool) (z : Point) :
    Uses (box c.f (c.base z) 107) (c.payment s z) := by
  intro ω η he
  have hb := (bill_uses c.scale c.Λ c.r (c.label s) (c.base z)).mono
    (box_mono c.drift.le (by decide : 101 ≤ 107)) ω η he
  rw [payment,payment,hb]
  exact congrArg (_+·) (Finset.sum_congr rfl fun _ _ => switch_uses c.scale _ _ _ _ _ _ ω η he)

theorem total_uses (s : Bool) (z : Point) (P : ℕ) :
    Uses (region (c.label s) (c.base z) P) (c.total s z P) := by
  intro ω η he
  unfold total
  apply congrArg (·/c.β)
  refine Finset.sum_congr rfl fun k hk => c.payment_uses _ _ _ _ ?_
  rw [c.base_advance]
  exact fun _ hp => he _ (box_subset_region _ _ hk hp)

theorem payment_translate (s : Bool) (z b : Point) (ω : Inputs) :
    c.payment s (z+b) ω = c.payment s z (shift (c.base b) ω) := by
  simp only [payment,toll,add_right_comm z b,c.base_add,bill_translate,switch_translate]

theorem total_translate (s : Bool) (z b : Point) (P : ℕ) (ω : Inputs) :
    c.total s (z+b) P ω = c.total s z P (shift (c.base b) ω) := by
  simp only [total,advance_translate,c.payment_translate]

theorem payment_reflect (s : Bool) (z : Point) (ω : Inputs) :
    c.payment (!s) (mirror z) (flip ω) = c.payment s z ω := by
  simp only [payment,toll,c.label_flip,c.base_mirror,orient_not,← mirror_add,
    bill_reflect,switch_reflect]

theorem total_reflect (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) :
    c.total (!s) (mirror z) P (flip ω) = c.total s z P ω := by
  simp only [total,advance_reflect,c.payment_reflect]

theorem total_bounded (P : ℕ) :
    ∃ M : ℝ, ∀ s z ω, c.total s z P ω ≤ M := by
  obtain ⟨C,_,hc⟩ := correction_bounded c.scale c.Λ c.r
  obtain ⟨D,_,hd⟩ := switch_bounded c.scale c.Λ c.r
  have hp (s : Bool) (z : Point) (ω : Inputs) : c.payment s z ω ≤ C + neighbors.card • D := by
    apply add_le_add (hc _ _ _).1
    refine Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_
    let : Nonempty Vertex := ⟨.site 0 0⟩
    exact ciSup_le (hd _ _ _ _ _)
  exact ⟨_,fun _ _ _ => div_le_div_of_nonneg_right
    (Finset.sum_le_card_nsmul _ _ _ fun _ _ => hp _ _ _) c.positive.le⟩

end Setup

end
end KPZ.Junction
