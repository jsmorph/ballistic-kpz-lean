module

public import KPZ.HeightMoments.Saving

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Barrier Real

variable {m n : ℕ} {ω : Sample m} {ν : Sample n} {r s : ℝ}

def integerCost (ω : Sample n) := cost {0} {0} ω

@[fun_prop] theorem measurable_integerCost : Measurable (integerCost (n := n)) :=
  cost_measurable _ _

theorem integer_bounds (ω : Sample n) : 0 ≤ integerCost ω ∧ integerCost ω ≤ speed*n :=
  ⟨capped_nonneg _ _,capped_upper _ _⟩

theorem integer_path (h : integerCost ν < r) : Passage ν {0} {0} r := by
  rcases le_total r (speed*n) with he|he
  · exact passage_of_cost_lt h he
  refine ⟨{0},stay 0,⟨fun i _ => Finset.mem_singleton_self _,fun i => ⟨0,Leg.wait _ _,?_⟩⟩,
    rfl,rfl,?_⟩
  · simp [stay,mul_add]
  intro i j _ _ hj
  change speed*j-speed*i ≤ r
  refine le_trans (sub_le_self _ (mul_nonneg speed_pos.le (Nat.cast_nonneg _))) ?_
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) speed_pos.le).trans he

def postpone (m : ℕ) (P : Track) : Track :=
  ⟨fun j => P.site (j-m),fun j => P.cost (j-m)⟩

theorem crossing_append {D : Box} (hω : Crossing D ω {0} {0} r)
    (hν : Crossing D ν {0} {0} s) : Crossing D (Fin.append ω ν) {0} {0} (r+s) := by
  obtain ⟨P,hp,hx,hy,hl⟩ := hω
  obtain ⟨Q,hq,hy',hz,hr⟩ := hν
  rw [Set.mem_singleton_iff] at hy hy'
  have he : P.site m = (postpone m Q).site m := by simp [postpone,hy,hy']
  have hh : Low (postpone m Q) m (m+n) s := fun i j hi hij hj =>
    hr (i-m) (j-m) (by omega) (by omega) (by omega)
  refine ⟨glue P (postpone m Q) m,⟨?_,?_⟩,?_,?_,hl.glue hh (Nat.zero_le m) (Nat.le_add_right _ _)⟩
  · intro i hi
    rcases le_total i m with h|h
    · rw [site_left _ _ h]
      exact hp.1 _ h
    rw [site_right he h]
    exact hq.1 (i-m) (by omega)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · simp only [Fin.append_left,Fin.val_castAdd]
      rw [site_left _ _ i.isLt.le,site_left _ _ i.isLt,cost_left _ _ i.isLt,
        cost_left _ _ i.isLt.le]
      exact hp.2 i
    · simp only [Fin.append_right,Fin.val_natAdd]
      have h₁ := Nat.le_add_right m j.val
      have h₂ := Nat.le_succ_of_le h₁
      rw [site_right he h₁,site_right he h₂,cost_right _ _ h₂,cost_right _ _ h₁,
        add_sub_add_right_eq_sub]
      simpa only [postpone,Nat.succ_eq_add_one,Nat.add_sub_cancel_left,add_assoc] using hq.2 j
  · rw [site_left _ _ (Nat.zero_le m)]
    exact hx
  · rw [site_right he (Nat.le_add_right _ _)]
    simpa [postpone] using hz

theorem append_bound (hω : Coherent ω) (hν : Coherent ν) :
    integerCost (Fin.append ω ν) ≤ integerCost ω+integerCost ν := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨A,hA⟩ := integer_path (show integerCost ω < integerCost ω + ε/2 by linarith)
  obtain ⟨D,hD⟩ := integer_path (show integerCost ν < integerCost ν + ε/2 by linarith)
  have h : Passage (Fin.append ω ν) {0} {0} (integerCost ω + ε/2 + (integerCost ν + ε/2)) :=
    ⟨A ∪ D,crossing_append (hA.widen hω Finset.subset_union_left)
      (hD.widen hν Finset.subset_union_right)⟩
  exact h.bound.trans_eq (by ring)

end
end KPZ.HeightMoments
