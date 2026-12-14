module

public import KPZ.Response.Marks
public import KPZ.Intervals.Cuts

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Marks

abbrev Slices := Slice × Slice

def slab (r : History) : Slice := fun B => restrict B r

def ring (x : ℤ) : Slice := slab [x]

theorem slab_consistent (r : History) : Consistent (slab r) :=
  fun _ _ h => restrict_restrict h r

theorem slab_append (r s : History) : slab (r ++ s) = join (slab r, slab s) :=
  funext fun _ => restrict_append _ _ _

def atBox (B : Box) (p : Slices) : Pair := (p.1 B, p.2 B)

def count (x : ℤ) (ω : Slice) := (cuts x (ω {x})).length

def splitAt (x : ℤ) (k : ℕ) (ω : Slice) : Slices :=
  let part := fun B : Box => view B (nth x k (ω (insert x B)))
  (fun B => (part B).1,fun B => (part B).2)

def before (x : ℤ) (p : Slices) : Slices := (p.1,join (ring x,p.2))
def after (x : ℤ) (p : Slices) : Slices := (join (p.1,ring x),p.2)

@[fun_prop] theorem measurable_atBox (B : Box) : Measurable (atBox B) := by
  unfold atBox
  fun_prop

@[fun_prop] theorem measurable_count (x : ℤ) : Measurable (count x) :=
  (show Measurable (fun r : History => (cuts x r).length) from .of_discrete).comp
    (measurable_pi_apply _)

@[fun_prop] theorem measurable_splitAt (x : ℤ) (k : ℕ) : Measurable (splitAt x k) := by
  have h (B : Box) : Measurable (fun ω : Slice => view B (nth x k (ω (insert x B)))) :=
    (show Measurable (fun r => view B (nth x k r)) from .of_discrete).comp (measurable_pi_apply _)
  exact (Measurable.of_eval fun B => (h B).fst).prodMk (Measurable.of_eval fun B => (h B).snd)

@[fun_prop] theorem measurable_before (x : ℤ) : Measurable (before x) := by
  unfold before
  fun_prop

@[fun_prop] theorem measurable_after (x : ℤ) : Measurable (after x) := by
  unfold after
  fun_prop

variable {x : ℤ} {k : ℕ} {A B : Box} {ω : Slice}

theorem count_eq (h : Consistent ω) (hx : x ∈ A) :
    count x ω = (cuts x (ω A)).length := by
  rw [count,← h {x} A (Finset.singleton_subset_iff.mpr hx),
    cuts_view (Finset.mem_singleton_self x), List.length_map]

theorem splitAt_view (h : Consistent ω) (hx : x ∈ A) (hB : B ⊆ A) (k : ℕ) :
    atBox B (splitAt x k ω) = view B (nth x k (ω A)) := by
  change view B (nth x k (ω (insert x B))) = _
  rw [← h (insert x B) A (Finset.insert_subset hx hB),nth_view (Finset.mem_insert_self x B)]
  simp [view,restrict_restrict (Finset.subset_insert x B)]

theorem splitAt_self (h : Consistent ω) (hx : x ∈ A) (k : ℕ) :
    atBox A (splitAt x k ω) = nth x k (ω A) := by
  rw [splitAt_view h hx (Finset.Subset.refl A), ← nth_view hx, h A A (Finset.Subset.refl A)]

theorem splitAt_consistent (h : Consistent ω) (x : ℤ) (k : ℕ) :
    Consistent (splitAt x k ω).1 ∧ Consistent (splitAt x k ω).2 := by
  have hpair (A B : Box) (hAB : A ⊆ B) :
      view A (atBox B (splitAt x k ω)) = atBox A (splitAt x k ω) := by
    have hx := Finset.mem_insert_self x B
    have hs := Finset.subset_insert x B
    rw [splitAt_view h hx hs, splitAt_view h hx (hAB.trans hs)]
    simp [view, restrict_restrict hAB]
  exact ⟨fun A B hAB => congrArg Prod.fst (hpair A B hAB),
    fun A B hAB => congrArg Prod.snd (hpair A B hAB)⟩

theorem join_before (h : Consistent ω) (hk : k < count x ω) :
    join (before x (splitAt x k ω)) = ω := by
  funext B
  have hx := Finset.mem_insert_self x B
  rw [count_eq h hx] at hk
  change (splitAt x k ω).1 B ++ (restrict B [x] ++ (splitAt x k ω).2 B) = ω B
  have hp := splitAt_view h hx (Finset.subset_insert x B) k
  have hr := congrArg (restrict B) (nth_rebuild hk)
  rw [h B _ (Finset.subset_insert x B),restrict_append] at hr
  rw [show (splitAt x k ω).1 B = _ from congrArg Prod.fst hp,
      show (splitAt x k ω).2 B = _ from congrArg Prod.snd hp]
  by_cases hb : x ∈ B <;> simpa [view,restrict_cons,hb] using hr.symm

theorem join_after (h : Consistent ω) (hk : k < count x ω) :
    join (after x (splitAt x k ω)) = ω := by
  exact (Intervals.join_assoc _ _ _).symm.trans (join_before h hk)

theorem consistent_join {p : Slices} (h : Consistent p.1) (g : Consistent p.2) :
    Consistent (join p) := by
  intro A B hAB
  simp only [join,restrict_append,h A B hAB,g A B hAB]

structure Split (ω : Slice) (p : Slices) : Prop where
  left : Consistent p.1
  right : Consistent p.2
  eq : join p = ω

theorem split_before (h : Consistent ω) (hk : k < count x ω) :
    Split ω (before x (splitAt x k ω)) := by
  obtain ⟨h₁,h₂⟩ := splitAt_consistent h x k
  exact ⟨h₁,consistent_join (p := (ring x,_)) (slab_consistent [x]) h₂,join_before h hk⟩

theorem split_after (h : Consistent ω) (hk : k < count x ω) :
    Split ω (after x (splitAt x k ω)) := by
  obtain ⟨h₁,h₂⟩ := splitAt_consistent h x k
  exact ⟨consistent_join (p := (_,ring x)) h₁ (slab_consistent [x]),h₂,join_after h hk⟩

def Local (ω : Slice) (B : Box) (G : Slices → ℝ) : Prop :=
  ∀ p, Split ω p → G p = G (slab (p.1 B), slab (p.2 B))

def jump (G : Slices → ℝ) (x : ℤ) (p : Slices) := G (after x p) - G (before x p)

theorem jump_zero {G : Slices → ℝ} (h : Consistent ω) (hG : Local ω B G)
    (hk : k < count x ω) (hx : x ∉ B) :
    jump G x (splitAt x k ω) = 0 := by
  rw [jump, hG _ (split_after h hk), hG _ (split_before h hk)]
  simp [after,before,join,ring,slab,restrict_cons,hx]

theorem telescope_slice {G : Slices → ℝ} (h : Consistent ω) (hG : Local ω B G) :
    (∑ x ∈ B, ∑ k ∈ Finset.range (count x ω), jump G x (splitAt x k ω)) =
      G (ω,Intervals.empty) - G (Intervals.empty,ω) := by
  let F := fun p : Pair => G (slab p.1, slab p.2)
  have hB : ∀ i ∈ ω B, i ∈ B := by
    intro i hi
    rw [← h B B (Finset.Subset.refl B), restrict] at hi
    simpa using (List.mem_filter.mp hi).2
  have he : Consistent Intervals.empty := fun _ _ _ => rfl
  have h₁ : Split ω (ω,Intervals.empty) := ⟨h,he,Intervals.join_empty ω⟩
  have h₂ : Split ω (Intervals.empty,ω) := ⟨he,h,rfl⟩
  rw [hG _ h₁,hG _ h₂]
  refine Eq.trans ?_ (telescope hB F)
  apply Finset.sum_congr rfl
  intro x hx
  rw [total, ← count_eq h hx]
  apply Finset.sum_congr rfl
  intro k hk
  have hnk := Finset.mem_range.mp hk
  rw [jump, hG _ (split_after h hnk), hG _ (split_before h hnk),← splitAt_self h hx k]
  simp [F,after,before,join,ring,slab,restrict_cons,hx,atBox]

end Marks

end Response

end
end KPZ
