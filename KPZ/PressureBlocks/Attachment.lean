module

public import KPZ.PressureBlocks.Search

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Barrier

abbrev Node := ℕ × ℤ

def offer (t : ℝ≥0) (x y : ℤ) (r : ℝ) : Set Slice :=
  {ξ | ∃ (D : Box) (k : ℕ), Leg (ξ D) x y k ∧ speed*t-k < r}

def deal {n : ℕ} (a b : Node) (r : ℝ) : Set (Sample n) :=
  {ω | a.1 ≤ b.1 ∧ slab a.1 b.1 ω ∈ offer (b.1-a.1:ℕ) a.2 b.2 r}

def link {n : ℕ} (A B : Set Node) (r : ℝ) : Set (Sample n) :=
  {ω | ∃ a ∈ A, ∃ b ∈ B, ω ∈ deal a b r}

variable {n : ℕ} {a b c : Node} {r s p q : ℝ} {A B : Set Node} {ω : Sample n}

theorem offer_measurable (t : ℝ≥0) (x y : ℤ) (r : ℝ) :
    MeasurableSet (offer t x y r) := by
  simp only [offer,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun D => MeasurableSet.iUnion fun k =>
    MeasurableSet.inter ?_ (MeasurableSet.const _)
  have hh : Measurable (fun ξ : Slice => ξ D) := measurable_pi_apply D
  exact hh (MeasurableSet.of_discrete (s := {ξ | Leg ξ x y k}))

theorem read_deal (hb : b.1 ≤ n) (r : ℝ) (a : Node) :
    Reads (n := n) (Set.Ico a.1 b.1) (deal a b r) := by
  by_cases ha : a.1 ≤ b.1
  · have he : deal (n := n) a b r = slab a.1 b.1 ⁻¹' offer (b.1-a.1:ℕ) a.2 b.2 r := by
      ext; simp [deal,ha]
    rw [he]
    exact Reads.slab ha hb (offer_measurable _ _ _ _)
  have he : deal (n := n) a b r = ∅ := by ext; simp [deal,ha]
  rw [he]
  exact ⟨MeasurableSet.empty,fun _ _ _ => Iff.rfl⟩

theorem deal_prob (ha : a.1 ≤ b.1) (hb : b.1 ≤ n) (r : ℝ) :
    (grid 1 n).real (deal a b r) =
      (clocks (b.1-a.1:ℕ)).real (offer (b.1-a.1:ℕ) a.2 b.2 r) := by
  have he : deal (n := n) a b r = slab a.1 b.1 ⁻¹' offer (b.1-a.1:ℕ) a.2 b.2 r := by
    ext; simp [deal,ha]
  rw [he]
  exact (slab_law ha hb).measureReal_preimage (offer_measurable _ _ _ _).nullMeasurableSet

theorem deal_append (h : Coherent ω) (hc : c.1 ≤ n)
    (ha : ω ∈ deal a b r) (hb : ω ∈ deal b c s) : ω ∈ deal a c (r+s) := by
  obtain ⟨ha,D,k,hl,hk⟩ := ha
  obtain ⟨hb,E,m,hg,hm⟩ := hb
  refine ⟨ha.trans hb,D∪E,k+m,?_,?_⟩
  · rw [slab_add ha hb hc]
    exact (hl.mono ((slab_consistent h ha (hb.trans hc)).sublist
      Finset.subset_union_left)).append
      (hg.mono ((slab_consistent h hb hc).sublist Finset.subset_union_right))
  rw [← span_eq ha] at hk
  rw [← span_eq hb] at hm
  rw [← span_eq (ha.trans hb),Nat.cast_add]
  unfold span at *
  linarith

theorem link_union (n : ℕ) (A B : Set Node) (r : ℝ) :
    link (n := n) A B r = ⋃ i : A × B, deal i.1 i.2 r := by
  ext ω
  simp only [link,Set.mem_ofPred_eq,Set.mem_iUnion]
  constructor
  · exact fun ⟨a,ha,b,hb,h⟩ => ⟨(⟨a,ha⟩,⟨b,hb⟩),h⟩
  exact fun ⟨i,h⟩ => ⟨_,i.1.prop,_,i.2.prop,h⟩

theorem link_measurable (hb : ∀ b ∈ B, b.1 ≤ n) (A : Set Node) (r : ℝ) :
    MeasurableSet (link (n := n) A B r) := by
  rw [link_union]
  exact MeasurableSet.iUnion fun i => (read_deal (hb _ i.2.prop) _ _).measurable

theorem append_test (A : Set Node) (r : ℝ) (f : Node → Node)
    (hf : ∀ b ∈ B, b.1 ≤ (f b).1) (hn : ∀ b ∈ B, (f b).1 ≤ n)
    (hp : ∀ b ∈ B, p ≤ (grid 1 n).real (deal b (f b) s)) :
    (grid 1 n).real (link A B r) * p ≤ (grid 1 n).real (link A (f '' B) (r+s)) := by
  rw [link_union]
  have ht (i : A × B) := (hf _ i.2.prop).trans (hn _ i.2.prop)
  refine search_forward (fun i : A × B => i.2.val.1) ht ?_ ?_
    (fun i => hp _ i.2.prop) ?_
  · exact fun i => (read_deal (ht i) _ _).mono (fun _ h => h.2)
  · exact fun i => (read_deal (hn _ i.2.prop) _ _).mono (fun _ h => h.1)
  exact fun ω hc i h h' => ⟨_,i.1.prop,_,⟨_,i.2.prop,rfl⟩,deal_append hc (hn _ i.2.prop) h h'⟩

theorem prepend_test (hb : ∀ b ∈ B, b.1 ≤ n) (r : ℝ) (f : Node → Node)
    (hn : ∀ a ∈ A, a.1 ≤ n)
    (hp : ∀ a ∈ A, p ≤ (grid 1 n).real (deal (f a) a s)) :
    (grid 1 n).real (link A B r) * p ≤ (grid 1 n).real (link (f '' A) B (s+r)) := by
  rw [link_union]
  refine search_backward (fun i : A × B => i.1.val.1) (fun i => hn _ i.1.prop) ?_ ?_
    (fun i => hp _ i.1.prop) ?_
  · exact fun i => (read_deal (hb _ i.2.prop) _ _).mono (fun _ h => h.1)
  · exact fun i => (read_deal (hn _ i.1.prop) _ _).mono (fun _ h => h.2)
  exact fun ω hc i h h' => ⟨_,⟨_,i.1.prop,rfl⟩,_,i.2.prop,deal_append hc (hb _ i.2.prop) h' h⟩

theorem attach (r : ℝ) (f g : Node → Node)
    (hn : ∀ a ∈ A, a.1 ≤ n)
    (hg : ∀ b ∈ B, b.1 ≤ (g b).1) (hn' : ∀ b ∈ B, (g b).1 ≤ n)
    (hp : ∀ a ∈ A, 1/2 ≤ (grid 1 n).real (deal (f a) a s))
    (hq : ∀ b ∈ B, 1/2 ≤ (grid 1 n).real (deal b (g b) s)) :
    (grid 1 n).real (link A B r) ≤
      4*(grid 1 n).real (link (f '' A) (g '' B) (s+(r+s))) := by
  have hu : ∀ b ∈ g '' B, b.1 ≤ n := by rintro _ ⟨b,hb,rfl⟩; exact hn' _ hb
  linarith only [append_test A r g hg hn' hq,prepend_test hu (r+s) f hn hp]

end
end KPZ.PressureBlocks
