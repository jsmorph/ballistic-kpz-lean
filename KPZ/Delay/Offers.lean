module

public import KPZ.Delay.RingCost

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {U H L : ℕ} {d j : ℤ} {p q r : History} {i : Bool} {b : ℝ}

def Grade (d : ℤ) (U : ℕ) (r : History) := depth r 0 < U ∧ depth r d < U

def half (z : ℤ) : ℝ := z + 1/2

theorem half_ordinary (z : ℤ) : ordinary (half z) := by
  intro n h
  unfold half at h
  have h₁ : z < n := by exact_mod_cast (show (z:ℝ) < n by linarith)
  have h₂ : n < z+1 := by exact_mod_cast (show (n:ℝ) < z+1 by linarith)
  omega

theorem Grade.offer (h : Grade d U r) (i : Bool) :
    ∃ z ∈ window 0 U, Favor d i r (half z) := by
  have h₁ := (best_le_depth r 0).trans_lt h.1
  have h₂ := (best_le_depth r d).trans_lt h.2
  cases i
  · refine ⟨(best r 0:ℤ) - best r d,mem_window.mpr (by omega),?_⟩
    simp [Favor,source,price,half]
    constructor <;> linarith
  · refine ⟨(best r 0:ℤ) - best r d - 1,mem_window.mpr (by omega),?_⟩
    simp [Favor,source,price,half]
    constructor <;> linarith

theorem leg_range {k : ℕ} (h : Leg p 0 j k) : j.natAbs ≤ depth p 0 := by
  obtain ⟨w,h,rfl,_⟩ := h
  have := decision_bound 0 w
  have := h.le_depth
  omega

theorem Grade.site (h : Grade d U (p ++ (r ++ q))) (hh : Hit d i j p r q) :
    j ∈ window 0 U := by
  obtain ⟨a,c,k,l,rfl,g⟩ := hh
  have hr : (p ++ a).Sublist (p ++ ((a ++ j::c) ++ q)) := by
    rw [List.append_assoc a]
    exact (List.sublist_append_left _ _).append_left _
  have h₀ := (depth_mono hr 0).trans_lt h.1
  rw [mem_window]
  cases i
  · have := leg_range g.jump
    omega
  · have := leg_range (j := j-1) g.wait
    omega

def Trouble (U H L : ℕ) :=
  {r : History | ∃ j ∈ window 0 U, ¬ Prepared H L j r}

def Benefit (d : ℤ) (U H L : ℕ) (p q : History) (i : Bool) (z : ℤ) :=
  {r : History | Good d i U H L p r q ∧ Favor d i (p ++ (r ++ q)) (half z)}

theorem benefits (hd : 0 < d) (p q : History) :
    {r | Change d p r q ∧ Grade d U (p ++ (r ++ q))} ⊆
      Trouble U H L ∪ ⋃ i : Bool, ⋃ z ∈ window 0 U, Benefit d U H L p q i z := by
  rintro r ⟨h,hg⟩
  obtain ⟨i,j,hj⟩ := h.hit hd
  have hj' := hg.site hj
  by_cases hp : Prepared H L j r
  · obtain ⟨z,hz,hf⟩ := hg.offer i
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion₂.mpr ⟨z,hz,⟨j,hj',hj,hp⟩,hf⟩⟩)
  exact Or.inl ⟨j,hj',hp⟩

end
end KPZ.Delay
