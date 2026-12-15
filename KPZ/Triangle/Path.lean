module

public import KPZ.Triangle.Basic

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k n m r : ℕ} {u v a b : ℝ} {z : Environment}
variable {p q : Node n} {x y : Table n}

inductive Route : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | nil (i j : ℕ) : Route 0 i j []
  | south {r i j : ℕ} {l : List (ℕ × ℕ)} : Route r (i+1) j l → Route (r+1) i j ((i,j)::l)
  | east {r i j : ℕ} {l : List (ℕ × ℕ)} : Route r i (j+1) l → Route (r+1) i j ((i,j)::l)

variable {l : List (ℕ × ℕ)}

theorem Route.length (h : Route r i j l) : l.length = r := by
  induction h <;> simp_all

theorem Route.sites (h : Route r i j l) (k : ℕ) (hk : k < l.length) :
    l[k].1 + l[k].2 = i+j+k := by
  induction h generalizing k with
  | nil => simp at hk
  | south h ih =>
    cases k with
    | zero => simp
    | succ k =>
      have he := ih k (by simpa using hk)
      simp only [List.getElem_cons_succ]
      omega
  | east h ih =>
    cases k with
    | zero => simp
    | succ k =>
      have he := ih k (by simpa using hk)
      simp only [List.getElem_cons_succ]
      omega

def total (x : Table n) (l : List (ℕ × ℕ)) :=
  (l.map fun p => read x p.1 p.2).sum

theorem Route.le_score (h : Route r i j l) (x : Table n) : total x l ≤ score x r i j := by
  induction h with
  | nil => simp [total,score]
  | south h ih =>
    simp only [total,List.map_cons,List.sum_cons,score]
    exact add_le_add le_rfl (le_max_of_le_left ih)
  | east h ih =>
    simp only [total,List.map_cons,List.sum_cons,score]
    exact add_le_add le_rfl (le_max_of_le_right ih)

theorem score_route (x : Table n) (r i j : ℕ) :
    ∃ l, Route r i j l ∧ total x l = score x r i j := by
  induction r generalizing i j with
  | zero => exact ⟨[],.nil _ _,by simp [total,score]⟩
  | succ r ih =>
    rcases le_total (score x r (i+1) j) (score x r i (j+1)) with h|h
    · obtain ⟨l,hl,he⟩ := ih i (j+1)
      exact ⟨_,.east hl,by simpa only [total,List.map_cons,List.sum_cons,score,max_eq_right h,add_right_inj] using he⟩
    obtain ⟨l,hl,he⟩ := ih (i+1) j
    exact ⟨_,.south hl,by simpa only [total,List.map_cons,List.sum_cons,score,max_eq_left h,add_right_inj] using he⟩

theorem value_max (x : Table n) :
    IsGreatest {s | ∃ l, Route n 0 0 l ∧ total x l = s} (value x) := by
  refine ⟨score_route x n 0 0,?_⟩
  rintro _ ⟨l,h,rfl⟩
  exact h.le_score x

end
end KPZ.Triangle
