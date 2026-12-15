module

public import KPZ.TriangleRSK.Step

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace RSK

variable {n i j k r : ℕ} {x y : Table n} {u : ℝ}

open Finset

def line (k : ℕ) (f : ℕ → ℕ → ℝ) := ∑ i ∈ range (k+1), f i (k-i)

theorem line_sum (hk : k<n) (x : Table n) :
    line k (read x) = ∑ p, if p.1.1+p.1.2=k then x p else 0 := by
  rw [line,← sum_filter]
  symm
  refine sum_bij (fun p _ => p.1.1) ?_ ?_ ?_ ?_
  · intro p hp
    have h := (mem_filter.mp hp).2
    exact mem_range.mpr (by omega)
  · intro p hp q hq he
    have h₁ := (mem_filter.mp hp).2
    have h₂ := (mem_filter.mp hq).2
    exact Subtype.ext (Prod.ext he (by omega))
  · intro i hi
    have he : i+(k-i)=k := by have := mem_range.mp hi; omega
    exact ⟨⟨(i,k-i),he.trans_lt hk⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  · intro p hp
    have h := (mem_filter.mp hp).2
    rw [show k-p.1.1=p.1.2 by omega,read_eq]

variable {f g : ℕ → ℕ → ℝ}

theorem line_congr (h : ∀ i j, i+j=k → f i j = g i j) : line k f = line k g := by
  exact sum_congr rfl (fun i hi => h _ _ (by have := mem_range.mp hi; omega))

theorem line_add (f g : ℕ → ℕ → ℝ) (k : ℕ) :
    line k (fun i j => f i j + g i j) = line k f + line k g := sum_add_distrib

theorem line_sub (f g : ℕ → ℕ → ℝ) (k : ℕ) :
    line k (fun i j => f i j - g i j) = line k f - line k g := by simp only [line,sum_sub_distrib]

private theorem ends (k : ℕ) (f : ℕ → ℕ → ℝ) :
    line (k+1) f = (∑ i ∈ range k, f (i+1) (k-i)) + f (k+1) 0 + f 0 (k+1) := by
  rw [line,sum_range_succ',sum_range_succ]
  simp only [Nat.add_sub_add_right,Nat.sub_self,Nat.sub_zero]

/-- Each internal edge contributes its maximum and its minimum.
The two boundary values complete the two copies of the middle layer. -/
theorem layers (x : Table n) (k : ℕ) :
    line (k+2) (lower x) + line k (upper x) = 2 * line (k+1) (read x) := by
  have he : line (k+2) (lower x) =
      line k (fun i j => max (read x i (j+1)) (read x (i+1) j)) +
      read x (k+1) 0 + read x 0 (k+1) := by
    rw [ends (k+1),lower,lower]
    apply congrArg (· + read x 0 (k+1))
    apply congrArg (· + read x (k+1) 0)
    apply sum_congr rfl
    intro i hi
    rw [show k+1-i=k-i+1 by have := mem_range.mp hi; omega,lower]
  have h₁ : line (k+1) (read x) =
      line k (fun i j => read x (i+1) j) + read x 0 (k+1) := by
    rw [line,sum_range_succ']
    simp only [line,Nat.add_sub_add_right,Nat.sub_zero]
  have h₂ : line (k+1) (read x) =
      line k (fun i j => read x i (j+1)) + read x (k+1) 0 := by
    rw [line,sum_range_succ,Nat.sub_self]
    apply congrArg (· + read x (k+1) 0)
    exact sum_congr rfl (fun i hi => by
      rw [show k+1-i=k-i+1 by have := mem_range.mp hi; omega])
  have h₃ : line k (fun i j => max (read x i (j+1)) (read x (i+1) j)) + line k (upper x) =
      line k (fun i j => read x i (j+1)) + line k (fun i j => read x (i+1) j) := by
    rw [← line_add,← line_add]
    exact line_congr (fun i j _ => by rw [upper,min_comm,max_add_min])
  linarith only [he,h₁,h₂,h₃]

end RSK

end
end KPZ.Triangle
