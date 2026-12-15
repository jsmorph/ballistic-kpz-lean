module

public import KPZ.Reference.Scale

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Set

variable {i j : ℤ} {m : ℕ}

def point (z : Environment) (i : ℤ) : ℕ → Row
  | 0 => fun _ => 0
  | m+1 => fun j =>
    (if j = i then point z i m j
     else if j = i+m+1 then point z i m (j-1)
     else max (point z i m (j-1)) (point z i m j)) + z m j - 2

@[fun_prop] theorem continuous_point (i : ℤ) (m : ℕ) (j : ℤ) :
    Continuous (fun z => point z i m j) := by
  induction m generalizing j with
  | zero => exact continuous_const
  | succ m ih =>
    simp only [point]
    split_ifs <;> fun_prop

theorem integrable_point (i : ℤ) (m : ℕ) (j : ℤ) :
    Integrable (fun z => point z i m j) field := by
  induction m generalizing j with
  | zero => exact integrable_const _
  | succ m ih =>
    have he : MeasurePreserving (fun z : Environment => z m j) field (expMeasure 1) :=
      (measurePreserving_eval_infinitePi (fun _ : ℤ => expMeasure 1) j).comp
        (measurePreserving_eval_infinitePi (fun _ : ℤ => iid (expMeasure 1)) (m:ℤ))
    have hi : Integrable (fun z : Environment => z m j) field :=
      he.integrable_comp_of_integrable (integrable_and_integral_id_expMeasure zero_lt_one).1
    simp only [point]
    refine Integrable.sub (Integrable.add ?_ hi) (integrable_const _)
    split_ifs
    · exact ih _
    · exact ih _
    exact (ih _).sup (ih _)

theorem point_lower (F : Row) (z : Environment) (h : i ∈ Icc (j-m) j) :
    F i + point z i m j ≤ ascend m F z j := by
  induction m generalizing j with
  | zero =>
    simp only [mem_Icc] at h
    have he : i = j := by omega
    simp [he,point,ascend]
  | succ m ih =>
    simp only [mem_Icc] at h
    rw [point,ascend,up,forward,← add_sub_assoc,← add_assoc]
    gcongr
    split_ifs with he he
    · exact le_max_of_le_right (ih (by rw [mem_Icc]; omega))
    · exact le_max_of_le_left (ih (by rw [mem_Icc]; omega))
    rw [← max_add_add_left]
    exact max_le_max (ih (by rw [mem_Icc]; omega)) (ih (by rw [mem_Icc]; omega))

theorem point_attained (F : Row) (z : Environment) (m : ℕ) (j : ℤ) :
    ∃ i ∈ Icc (j-m) j, ascend m F z j ≤ F i + point z i m j := by
  induction m generalizing j with
  | zero => exact ⟨j,by simp,by simp [ascend,point]⟩
  | succ m ih =>
    rw [ascend,up,forward]
    rcases le_total (ascend m F z (j-1)) (ascend m F z j) with h|h
    · obtain ⟨i,hi,hv⟩ := ih j
      rw [mem_Icc] at hi
      refine ⟨i,by rw [mem_Icc]; omega,?_⟩
      rw [max_eq_right h,point,← add_sub_assoc,← add_assoc]
      gcongr
      split_ifs with he he
      · exact hv
      · omega
      exact hv.trans (add_le_add_right (le_max_right _ _) _)
    · obtain ⟨i,hi,hv⟩ := ih (j-1)
      rw [mem_Icc] at hi
      refine ⟨i,by rw [mem_Icc]; omega,?_⟩
      rw [max_eq_left h,point,← add_sub_assoc,← add_assoc]
      gcongr
      split_ifs with he he
      · omega
      · exact hv
      exact hv.trans (add_le_add_right (le_max_left _ _) _)

theorem point_max (F : Row) (z : Environment) (m : ℕ) (j : ℤ) :
    ∃ i ∈ Icc (j-m) j, ascend m F z j = F i + point z i m j := by
  obtain ⟨i,hi,h⟩ := point_attained F z m j
  exact ⟨i,hi,h.antisymm (point_lower F z hi)⟩

end
end KPZ.Reference
