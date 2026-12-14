module

public import KPZ.Junction.Plan

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

namespace Setup

variable (c : Setup) {w : List Point} {z y : Point} {J P : ℕ} {u b : ℝ}

def chargeList (P : ℕ) (w : List Point) (ω : Inputs) :=
  2*joinBound P * (w.map (fun x => c.light P x ω)).sum

theorem chargeList_append (P : ℕ) (w l : List Point) (ω : Inputs) :
    c.chargeList P (w++l) ω = c.chargeList P w ω + c.chargeList P l ω := by
  rw [chargeList,chargeList,chargeList,List.map_append,List.sum_append,mul_add]

theorem chargeList_nonneg (P : ℕ) (w : List Point) (ω : Inputs) :
    0 ≤ c.chargeList P w ω := by
  apply mul_nonneg (mul_nonneg (by norm_num) (joinBound_pos _).le)
  exact List.sum_nonneg (by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact c.light_nonneg _ _ _)

private theorem plan_link (hs : Spacing J P) (h : Plan J z y w) (ω : Inputs)
    {S : Set Vertex} (hh : ∀ x ∈ w, c.around x (3*P) ⊆ S) :
    c.Linked ω (c.junction P z ω) (c.junction P y ω)
      (c.chargeList P w ω - joinBound P * (c.light P z ω + c.light P y ω)) S := by
  induction h with
  | stop z =>
    have ht : c.node P z ω ∈ S := hh z List.mem_cons_self
      ((c.node_distance P z ω).trans (by have := hs.big; omega))
    have h₁ := Linked.wait (a := c.junction P z ω) c ω ht
    apply h₁.mono _ (Set.Subset.refl _)
    simp only [chargeList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    exact le_of_eq (by ring)
  | @step z x y l hk _ ih =>
    have hx := (c.hop hs hk ω).mono le_rfl (hh z List.mem_cons_self)
    have hy := ih (fun a ha => hh a (List.mem_cons_of_mem _ ha))
    apply (hx.append hy).mono _ (Set.Subset.refl _)
    simp only [chargeList,List.map_cons,List.sum_cons]
    exact le_of_eq (by ring)

theorem connect_plan (hs : Spacing J P) (h : Plan J z y w) (ω : Inputs)
    {S : Set Vertex} (hh : ∀ x ∈ w, c.around x (3*P) ⊆ S) :
    c.Linked ω (c.junction P z ω) (c.junction P y ω) (c.chargeList P w ω) S :=
  (c.plan_link hs h ω hh).mono (sub_le_self _ (mul_nonneg (joinBound_pos P).le
    (add_nonneg (c.light_nonneg _ _ _) (c.light_nonneg _ _ _)))) (Set.Subset.refl _)

theorem connect_near (hs : Spacing J P) (h : Plan J z y w) (ω : Inputs) :
    c.Linked ω (c.junction P z ω) (c.junction P y ω) (c.chargeList P w ω)
      (c.around z ((y.1-z.1).toNat+3*P)) :=
  c.connect_plan hs h ω (fun _ hx => around_add (h.near hx))

theorem connect_free (hs : Spacing J P) (h : Plan J z y w) (ω : Inputs) :
    c.Linked ω (c.junction P z ω) (c.junction P y ω) (c.chargeList P w ω) Set.univ :=
  c.connect_plan hs h ω (fun _ _ => Set.subset_univ _)

def corridor (u b : ℝ) (P : ℕ) : Set Vertex :=
  {v | |(c.column v:ℝ) - (u*c.row v+b)| ≤ 6*P+1}

theorem around_corridor (hu : |u| ≤ 1) (hz : Aligned u b z) :
    c.around z (3*P) ⊆ c.corridor u b P := by
  intro v hv
  obtain ⟨ht,hx⟩ := distance_bounds.mp (show Lattice.distance z (c.tile v) ≤ 3*P from hv)
  simp only [tile] at ht hx
  have ht' : |(c.row v:ℝ)-z.1| ≤ 3*P := by exact_mod_cast ht
  have hx' : |(c.column v:ℝ)-z.2| ≤ 3*P := by exact_mod_cast hx
  have hh : |u*((c.row v:ℝ)-z.1)| ≤ 3*P := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans ht'
  rw [Aligned,abs_le] at hz
  rw [abs_le] at hh hx'
  rw [corridor,Set.mem_ofPred_eq,abs_le]
  constructor <;> linarith

theorem connect_aligned (hs : Spacing J P) (h : Plan J z y w) (hu : |u| ≤ 1)
    (hh : ∀ x ∈ w, Aligned u b x) (ω : Inputs) :
    c.Linked ω (c.junction P z ω) (c.junction P y ω) (c.chargeList P w ω)
      (c.corridor u b P) :=
  c.connect_plan hs h ω (fun x hx => c.around_corridor hu (hh x hx))

theorem connect (hs : Spacing J P) {ν : ℝ} (hν : ν ≤ 1) (hv : 100002 ≤ (1-ν)*J)
    (ht : (J:ℤ) ≤ y.1-z.1) (hx : |(y.2:ℝ)-z.2| ≤ ν*((y.1:ℝ)-z.1)) :
    ∃ u b w, |u| ≤ ν ∧ (z.2:ℝ) = u*z.1+b ∧ (y.2:ℝ) = u*y.1+b ∧
      Plan J z y w ∧ (∀ x ∈ w, Aligned u b x) ∧
      ∀ ω, c.Linked ω (c.junction P z ω) (c.junction P y ω) (c.chargeList P w ω)
        (c.corridor u b P) := by
  obtain ⟨u,b,w,hu,hz,hy,hw,hw'⟩ := plan_interior (by have := hs.large; omega) hv ht hx
  exact ⟨u,b,w,hu,hz,hy,hw,hw',c.connect_aligned hs hw (hu.trans hν) hw'⟩

end Setup

end
end KPZ.Junction
