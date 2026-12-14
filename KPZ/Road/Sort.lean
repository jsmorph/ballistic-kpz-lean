module

public import KPZ.Road.Route

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

theorem stepCost_min (Λ : ℕ) (z : Environment) (j x y : ℤ) :
    stepCost Λ z j x x ≤ stepCost Λ z j x y := by
  by_cases h : y = x
  · subst y
    exact le_rfl
  rw [stepCost_stay,stepCost_jump _ _ _ h,cost,cost,sub_le_sub_iff_left]
  simp only [pay]
  split <;> simp [Move.reward]

theorem stepCost_uncross (Λ : ℕ) (z : Environment) (j : ℤ) {x y a b : ℤ}
    (ha : |a-x| ≤ 1) (hb : |b-y| ≤ 1) (h : x ≤ y) (h' : b ≤ a) :
    stepCost Λ z j x b + stepCost Λ z j y a ≤
      stepCost Λ z j x a + stepCost Λ z j y b := by
  rcases h.eq_or_lt with rfl|h
  · exact le_of_eq (add_comm _ _)
  rcases h'.eq_or_lt with rfl|h'
  · exact le_rfl
  rw [abs_le] at ha hb
  rw [show b = x by omega,show a = y by omega]
  exact add_le_add (stepCost_min _ _ _ _ _) (stepCost_min _ _ _ _ _)

theorem stepCost_sort (Λ : ℕ) (z : Environment) (j : ℤ) {x y a b : ℤ}
    (ha : |a-x| ≤ 1) (hb : |b-y| ≤ 1) :
    stepCost Λ z j (min x y) (min a b) + stepCost Λ z j (max x y) (max a b) ≤
      stepCost Λ z j x a + stepCost Λ z j y b := by
  rcases le_total x y with h|h <;> rcases le_total a b with h'|h'
  · rw [min_eq_left h,max_eq_right h,min_eq_left h',max_eq_right h']
  · rw [min_eq_left h,max_eq_right h,min_eq_right h',max_eq_left h']
    exact stepCost_uncross _ _ _ ha hb h h'
  · rw [min_eq_right h,max_eq_left h,min_eq_left h',max_eq_right h',add_comm _ (stepCost Λ z j y b)]
    exact stepCost_uncross _ _ _ hb ha h h'
  · rw [min_eq_right h,max_eq_left h,min_eq_right h',max_eq_left h',add_comm]

namespace Route

variable (r t : Route) {Λ : ℕ} {f : Frame} {j : ℤ} {n : ℕ}

def low : Route where
  site ω j := min (r.site ω j) (t.site ω j)
  measurable j := (r.measurable j).min (t.measurable j)
  finite j := ((r.finite j).union (t.finite j)).subset (Set.range_subset_iff.mpr fun ω => by
    rcases le_total (r.site ω j) (t.site ω j) with h|h
    · rw [min_eq_left h]; exact Or.inl (Set.mem_range_self _)
    · rw [min_eq_right h]; exact Or.inr (Set.mem_range_self _))
  steps ω j := by
    have h := abs_le.mp (r.steps ω j)
    have h' := abs_le.mp (t.steps ω j)
    rw [abs_le]
    omega

def high : Route where
  site ω j := max (r.site ω j) (t.site ω j)
  measurable j := (r.measurable j).max (t.measurable j)
  finite j := ((r.finite j).union (t.finite j)).subset (Set.range_subset_iff.mpr fun ω => by
    rcases le_total (r.site ω j) (t.site ω j) with h|h
    · rw [max_eq_right h]; exact Or.inr (Set.mem_range_self _)
    · rw [max_eq_left h]; exact Or.inl (Set.mem_range_self _))
  steps ω j := by
    have h := abs_le.mp (r.steps ω j)
    have h' := abs_le.mp (t.steps ω j)
    rw [abs_le]
    omega

theorem sort_charge (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :
    (r.low t).charge Λ j n ω + (r.high t).charge Λ j n ω ≤
      r.charge Λ j n ω + t.charge Λ j n ω := by
  unfold charge travel
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => stepCost_sort Λ _ _ (r.steps ω _) (t.steps ω _)

theorem sort_mark (Λ : ℕ) (j : ℤ) (ω : Inputs) :
    (r.low t).mark Λ j ω + (r.high t).mark Λ j ω =
      r.mark Λ j ω + t.mark Λ j ω := by
  simp only [mark,low,high]
  rcases le_total (r.site ω j) (t.site ω j) with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,add_comm]

theorem sort_defect (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :
    (r.low t).defect Λ j n ω + (r.high t).defect Λ j n ω ≤
      r.defect Λ j n ω + t.defect Λ j n ω := by
  unfold defect
  linarith [r.sort_mark t Λ j ω,r.sort_mark t Λ (j+n) ω,r.sort_charge t Λ j n ω]

theorem sort_budget (Λ : ℕ) (j : ℤ) (n : ℕ) :
    (r.low t).budget Λ j n + (r.high t).budget Λ j n ≤
      r.budget Λ j n + t.budget Λ j n := by
  unfold budget
  have hi (p : Route) := (p.defect_regular Λ j n).2
  rw [← integral_add (hi _) (hi _),← integral_add (hi _) (hi _)]
  exact integral_mono ((hi _).add (hi _)) ((hi _).add (hi _)) (r.sort_defect t Λ j n)

theorem low_budget (hΛ : 0 < Λ) (j : ℤ) (n : ℕ) :
    (r.low t).budget Λ j n ≤ r.budget Λ j n + t.budget Λ j n :=
  (le_add_of_nonneg_right ((r.high t).budget_nonneg hΛ j n)).trans (r.sort_budget t Λ j n)

theorem high_budget (hΛ : 0 < Λ) (j : ℤ) (n : ℕ) :
    (r.high t).budget Λ j n ≤ r.budget Λ j n + t.budget Λ j n :=
  (le_add_of_nonneg_left ((r.low t).budget_nonneg hΛ j n)).trans (r.sort_budget t Λ j n)

variable {r t}

theorem Fits.low (hr : r.Fits f j n) (ht : t.Fits f j n) : (r.low t).Fits f j n := by
  constructor
  · intro ω i hi hi'
    simp only [Route.low]
    rcases le_total (r.site ω i) (t.site ω i) with h|h
    · rw [min_eq_left h]; exact hr.1 _ _ hi hi'
    · rw [min_eq_right h]; exact ht.1 _ _ hi hi'
  · intro ω ω' i hi hi' h
    simp only [Route.low,(hr.2 ω ω' i hi hi' h).1,(hr.2 ω ω' i hi hi' h).2,
      (ht.2 ω ω' i hi hi' h).1,(ht.2 ω ω' i hi hi' h).2,and_self]

theorem Fits.high (hr : r.Fits f j n) (ht : t.Fits f j n) : (r.high t).Fits f j n := by
  constructor
  · intro ω i hi hi'
    simp only [Route.high]
    rcases le_total (r.site ω i) (t.site ω i) with h|h
    · rw [max_eq_right h]; exact ht.1 _ _ hi hi'
    · rw [max_eq_left h]; exact hr.1 _ _ hi hi'
  · intro ω ω' i hi hi' h
    simp only [Route.high,(hr.2 ω ω' i hi hi' h).1,(hr.2 ω ω' i hi hi' h).2,
      (ht.2 ω ω' i hi hi' h).1,(ht.2 ω ω' i hi hi' h).2,and_self]

end Route

end
end KPZ.Road
