module

public import KPZ.Response.Prizes

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Marks

open Intervals

structure Legal (p : Slices) : Prop where
  first : Consistent p.1
  second : Consistent p.2
  depth : ∀ i, FiniteDepth (join p) i

def Marked (p : Slices) := Coherent p ∧ ∀ x i, FiniteDepth (join (before x p)) i

variable {p : Slices} {x y : ℤ} {k : ℕ}

theorem legal_measurable (x : ℤ) :
    MeasurableSet {p | ∀ i, FiniteDepth (join (before x p)) i} := by
  simp only [FiniteDepth,Set.ofPred_forall,Set.ofPred_exists]
  refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun B => ?_
  have h : Measurable (fun p => KPZ.depth ((join (before x p)) B) i) :=
    (Measurable.of_discrete (f := fun r : History => KPZ.depth r i)).comp
      ((measurable_pi_apply B).comp (measurable_join.comp (measurable_before x)))
  exact measurableSet_le h measurable_const

theorem marked (t : ℝ≥0) : ∀ᵐ p ∂law 0 t, Marked p := by
  apply (ae_coherent 0 t).and
  apply ae_all_iff.mpr
  intro x
  rw [law_eq 0 x]
  apply ae_law (legal_measurable x)
  filter_upwards [clocks_consistent t,finite_depth t] with ω hc hd k hk
  rwa [join_before hc hk]

theorem Legal.left (h : Legal p) (i : ℤ) : FiniteDepth p.1 i := by
  obtain ⟨n,hn⟩ := h.depth i
  exact ⟨n,fun B => (depth_mono (List.sublist_append_left _ _) _).trans (hn B)⟩

theorem Legal.right (h : Legal p) (i : ℤ) : FiniteDepth p.2 i := by
  obtain ⟨n,hn⟩ := h.depth i
  exact ⟨n,fun B => (depth_mono (List.sublist_append_right _ _) _).trans (hn B)⟩

theorem Marked.before (h : Marked p) (x : ℤ) : Legal (Marks.before x p) :=
  ⟨h.1.1,consistent_join (p := (ring x,p.2)) (slab_consistent _) h.1.2,h.2 x⟩

theorem Marked.after (h : Marked p) (x : ℤ) : Legal (Marks.after x p) := by
  refine ⟨consistent_join (p := (p.1,ring x)) h.1.1 (slab_consistent _),h.1.2,?_⟩
  unfold Marks.after
  rw [← join_assoc]
  exact h.2 x

theorem Marked.front (h : Marked p) (x : ℤ) : Legal (p.1,ring x) :=
  ⟨h.1.1,slab_consistent _,(h.after x).left⟩

theorem Marked.back (h : Marked p) (x : ℤ) : Legal (ring x,p.2) :=
  ⟨slab_consistent _,h.1.2,(h.before x).right⟩

theorem Marked.legal (h : Marked p) : Legal p := by
  refine ⟨h.1.1,h.1.2,fun i => ?_⟩
  obtain ⟨n,hn⟩ := h.2 0 i
  refine ⟨n,fun B => (depth_mono ?_ _).trans (hn B)⟩
  exact (List.sublist_append_right _ _).append_left _

theorem Legal.seed_le (h : Legal p) (hk : passageScore x y p.1 = ↑k) :
    k + seed y p.2 ≤ seed x (join p) := by
  obtain ⟨B,w,hp,he,hs⟩ := score_has_path hk
  simpa [he,hs] using continue_path hp h.first h.second (h.right _) (h.depth x)

theorem Legal.seed_attained (h : Legal p) (x : ℤ) :
    ∃ y : ℤ, ∃ k : ℕ, passageScore x y p.1 = ↑k ∧ seed x (join p) = k + seed y p.2 := by
  obtain ⟨z,hz⟩ := freeEnd_exists (h.depth x)
  obtain ⟨y,k,l,hk,hl,he⟩ := passage_split h.left h.right h.first h.second (h.depth x) hz
  have h₁ := (passageScore_eq.mp hl).le_seed (h.right y)
  have h₂ := h.seed_le hk
  exact ⟨y,k,hk,by omega⟩

theorem Legal.initial {ω : Slice} (hc : Consistent ω) (hd : ∀ i, FiniteDepth ω i) :
    Legal (empty,ω) :=
  ⟨fun _ _ _ => rfl,hc,hd⟩

theorem Legal.final {ω : Slice} (hc : Consistent ω) (hd : ∀ i, FiniteDepth ω i) :
    Legal (ω,empty) :=
  ⟨hc,fun _ _ _ => rfl,by rwa [join_empty]⟩

theorem seed_empty (x : ℤ) : seed x empty = 0 := by
  simp [seed,empty,best,evolve]

theorem empty_score (hk : passageScore x y empty = ↑k) : x = y ∧ k = 0 := by
  obtain ⟨B,w,hp,e,s⟩ := score_has_path hk
  change Path [] x w at hp
  cases hp
  exact ⟨e,s.symm⟩

end Marks

end Response

end
end KPZ
