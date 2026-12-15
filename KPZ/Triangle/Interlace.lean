module

public import KPZ.Triangle.Fan
public import KPZ.Triangle.Rows

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set
variable {i j k m n : ℕ} {u v : ℝ}
variable {x : Row (m+1)} {w : Strip (m+1)}

theorem entry_second (x : Row (m+1)) (w : Strip (m+1)) (i : Fin m) :
    entry x w i (i+2) = w (second i) := entry_side x w (second i)

theorem Fan.same (h : Fan u x w) : w ∘ first ∈ Same u x := by
  rw [same_interval h.ordered]
  refine ⟨fun i => ⟨?_,(h.bound (first i)).2⟩,?_⟩
  · have he := h.east i i le_rfl (by omega)
    rwa [entry_diag _ _ i.isLt,entry_first] at he
  intro i
  have he := h.south i (i+1) (by omega) (by omega)
  change entry x w i.castSucc (i.castSucc+1) ≤ entry x w i.succ i.succ at he
  rwa [entry_first,entry_diag _ _ i.succ.isLt] at he

theorem Fan.short (h : Fan u x w) : w ∘ second ∈ Short (w ∘ first) := by
  rw [Short,mem_univ_pi]
  intro i
  have h₁ := h.east i (i+1) (by omega) (by omega)
  have h₂ := h.south i (i+2) (by omega) (by omega)
  change entry x w i.castSucc (i.castSucc+1) ≤ entry x w i (i+2) at h₁
  change entry x w i (i+2) ≤ entry x w i.succ (i.succ+1) at h₂
  rw [entry_first,entry_second] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem Fan.inner (h : Fan u x w) : Fan u (w ∘ second) (w ∘ past) := by
  constructor
  · intro i j hi hj
    rw [entry_shift x w hi hj]
    exact h.bounded _ _ (by omega) (by omega)
  · intro i j hi hj
    rw [entry_shift x w hi (by omega),entry_shift x w (by omega) (by omega)]
    exact h.east _ _ (by omega) (by omega)
  intro i j hi hj
  rw [entry_shift x w hi.le (by omega),entry_shift x w (by omega) (by omega)]
  exact h.south _ _ (by omega) (by omega)

theorem fan_iff :
    Fan u x w ↔ x ∈ Ordered (m+1) u ∧ w ∘ first ∈ Same u x ∧
      w ∘ second ∈ Short (w ∘ first) ∧ Fan u (w ∘ second) (w ∘ past) := by
  refine ⟨fun h => ⟨h.ordered,h.same,h.short,h.inner⟩,?_⟩
  rintro ⟨hx,hy,hz,h⟩
  obtain ⟨h₁,h₂⟩ := (same_interval hx).mp hy
  have hy' := ordered_same hx hy
  rw [Short,mem_univ_pi] at hz
  constructor
  · intro i j hi hj
    by_cases h₀ : i = j
    · subst j
      rw [entry_diag _ _ (by omega)]
      exact hx.2 _
    by_cases h₀' : j = i+1
    · subst j
      have hi' : i < m+1 := by omega
      exact (entry_first x w ⟨i,hi'⟩).symm ▸ hy'.2 ⟨i,hi'⟩
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ j)
    rw [add_comm] at hr
    subst j
    rw [← entry_shift x w (by omega) (by omega)]
    exact h.bounded _ _ (by omega) (by omega)
  · intro i j hi hj
    by_cases h₀ : i = j
    · subst j
      have hi' : i < m+1 := by omega
      rw [entry_diag _ _ hi']
      exact (h₁ ⟨i,hi'⟩).1.trans_eq (entry_first x w ⟨i,hi'⟩).symm
    by_cases h₀' : j = i+1
    · subst j
      let l : Fin m := ⟨i,by omega⟩
      exact (entry_first x w l.castSucc).trans_le
        ((hz l).1.trans_eq (entry_second x w l).symm)
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ j)
    rw [add_comm] at hr
    subst j
    simpa only [entry_shift x w (show i ≤ r by omega) (show i+r < 2*m by omega),
      entry_shift x w (show i ≤ r+1 by omega) (show i+(r+1) < 2*m by omega)]
      using h.east i r (by omega) (by omega)
  intro i j hi hj
  by_cases h₀ : j = i+1
  · subst j
    let l : Fin m := ⟨i,by omega⟩
    exact (entry_first x w l.castSucc).trans_le
      ((h₂ l).trans_eq (entry_diag x w l.succ.isLt).symm)
  by_cases h₀' : j = i+2
  · subst j
    let l : Fin m := ⟨i,by omega⟩
    exact (entry_second x w l).trans_le
      ((hz l).2.trans_eq (entry_first x w l.succ).symm)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ j)
  rw [add_comm] at hr
  subst j
  rw [← entry_shift x w (by omega) (by omega),← entry_shift x w (by omega) (by omega)]
  exact h.south _ _ (by omega) (by omega)

end
end KPZ.Triangle
