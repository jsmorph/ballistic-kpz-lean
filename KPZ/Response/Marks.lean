module

public import KPZ.Mean

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Marks

abbrev Pair := History × History

def prepend (i : ℤ) (p : Pair) : Pair := (i :: p.1, p.2)

def view (B : Box) (p : Pair) : Pair := (restrict B p.1, restrict B p.2)

def cuts (x : ℤ) : History → List Pair
  | [] => []
  | i :: r =>
    let l := (cuts x r).map (prepend i)
    if i = x then ([],r) :: l else l

def nth (x : ℤ) (k : ℕ) (r : History) : Pair :=
  (cuts x r)[k]?.getD ([],[])

theorem cuts_length (x : ℤ) (r : History) : (cuts x r).length = r.count x := by
  induction r with
  | nil => rfl
  | cons i r ih => by_cases h : i = x <;> simp [cuts,h,ih]

theorem cuts_view {x : ℤ} {B : Box} (hx : x ∈ B) (r : History) :
    cuts x (restrict B r) = (cuts x r).map (view B) := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    by_cases hi : i ∈ B
    · by_cases e : i = x <;>
        simp [cuts,restrict_cons,hi,ih,e,List.map_map,Function.comp_def,prepend,view,hx]
    · have e : i ≠ x := fun h => hi (h ▸ hx)
      simp [cuts,restrict_cons,hi,ih,e,List.map_map,Function.comp_def,prepend,view]

theorem nth_view {x : ℤ} {B : Box} (hx : x ∈ B) (k : ℕ) (r : History) :
    nth x k (restrict B r) = view B (nth x k r) := by
  rw [nth,nth,cuts_view hx,List.getElem?_map]
  exact Option.getD_map (view B) ([],[]) _

theorem rebuild {x : ℤ} {r : History} {p : Pair} (h : p ∈ cuts x r) :
    r = p.1 ++ x :: p.2 := by
  induction r generalizing p with
  | nil => simp [cuts] at h
  | cons i r ih =>
    suffices hmap : ∀ q ∈ (cuts x r).map (prepend i), i :: r = q.1 ++ x :: q.2 by
      by_cases hi : i = x
      · simp only [cuts,hi,↓reduceIte,List.mem_cons] at h
        rcases h with rfl | h
        · simp [hi]
        · exact hmap _ (by simpa [hi] using h)
      · exact hmap _ (by simpa [cuts,hi] using h)
    intro q hq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    simpa [prepend] using congrArg (List.cons i) (ih hu)

theorem nth_rebuild {x : ℤ} {r : History} {k : ℕ} (hk : k < (cuts x r).length) :
    r = (nth x k r).1 ++ x :: (nth x k r).2 := by
  apply rebuild
  rw [nth,List.getElem?_eq_getElem hk]
  exact List.getElem_mem hk

variable {M : Type*} [AddCommMonoid M]

def total (x : ℤ) (F : Pair → M) (r : History) :=
  ∑ k ∈ Finset.range (cuts x r).length, F (nth x k r)

theorem total_cons (x i : ℤ) (F : Pair → M) (r : History) :
    total x F (i :: r) = total x (F ∘ prepend i) r + (if i = x then F ([],r) else 0) := by
  have hm : ∀ k < (cuts x r).length,
      F (((cuts x r).map (prepend i))[k]?.getD ([],[])) = (F ∘ prepend i) (nth x k r) := by
    intro k hk
    rw [List.getElem?_map,nth,List.getElem?_eq_getElem hk]
    rfl
  by_cases hi : i = x
  · simp only [total,cuts,hi,↓reduceIte,List.length_cons,List.length_map,Finset.sum_range_succ']
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    subst i
    simpa [nth,cuts] using hm k (Finset.mem_range.mp hk)
    simp [nth,cuts]
  · simp only [total,cuts,hi,↓reduceIte,List.length_map,add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    simpa [nth,cuts,hi] using hm k (Finset.mem_range.mp hk)

theorem words_total {x y : ℤ} {B : Box} (hx : x ∈ B) (hy : y ∈ B) (n : ℕ) (F : Pair → M) :
    ∑ r ∈ words B n, total x F r = ∑ r ∈ words B n, total y F r := by
  induction n generalizing F with
  | zero => simp [words,total,cuts]
  | succ n ih =>
    rw [words_sum_succ,words_sum_succ]
    simp_rw [total_cons,Finset.sum_add_distrib,ih,← Finset.ite_sum_zero]
    simp [hx,hy]

theorem telescope {B : Box} {r : History} (hr : ∀ i ∈ r, i ∈ B) (F : Pair → ℝ) :
    (∑ x ∈ B, total x (fun p => F (p.1 ++ [x],p.2) - F (p.1,x :: p.2)) r) =
      F (r,[]) - F ([],r) := by
  induction r generalizing F with
  | nil => simp [total,cuts]
  | cons i r ih =>
    have hi := hr i (by simp)
    have h := ih (fun j hj => hr j (List.mem_cons_of_mem i hj)) (F ∘ prepend i)
    simp_rw [total_cons,Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq, ite_eq_left hi]
    change (∑ x ∈ B, total x (fun p =>
      (F ∘ prepend i) (p.1 ++ [x],p.2) - (F ∘ prepend i) (p.1,x :: p.2)) r) + _ = _
    rw [h]
    simp [prepend]

end Marks

end Response

end
end KPZ
