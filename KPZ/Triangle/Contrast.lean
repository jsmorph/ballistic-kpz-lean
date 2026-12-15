module

public import KPZ.Triangle.Root

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set
variable {i j k m n : ℕ} {u v : ℝ}
variable {t : Table (2*m)} {w : Strip m} {x : Row m}

def contrast (w : Strip m) :=
  ∑ p, if (p.1.1+p.1.2+1)%2 = 0 then w p else -w p

@[fun_prop] theorem continuous_contrast (m : ℕ) :
    Continuous (contrast (m := m)) := by
  unfold contrast
  refine continuous_finsetSum _ (fun _ _ => ?_)
  split <;> fun_prop

theorem alternating_eq (t : Table (2*m)) :
    alternating t = - (∑ i, t (center i)) + (contrast (t ∘ upper) + contrast (t ∘ lower)) := by
  unfold alternating
  rw [← (combine m).sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type,← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change (if (i.val+i.val+1)%2 = (2*m)%2 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(i.val+i.val+1)%2 = (2*m)%2)]
    rfl
  rw [show (2*m)%2 = 0 by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  change (if (p.1.2+p.1.1+1)%2 = 0 then t (lower p) else -t (lower p)) = _
  rw [add_comm p.1.2 p.1.1]
  rfl

theorem contrast_eq (w : Strip (m+1)) :
    contrast w = (∑ i, w (first i)) + (-(∑ i, w (second i)) + contrast (w ∘ past)) := by
  unfold contrast
  rw [← (peel m).sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type,← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change (if (i.val+(i.val+1)+1)%2 = 0 then w (first i) else _) = _
    rw [ite_eq_left (by omega : (i.val+(i.val+1)+1)%2 = 0)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change (if (i.val+(i.val+2)+1)%2 = 0 then _ else -w (second i)) = _
    rw [ite_eq_right (by omega : ¬(i.val+(i.val+2)+1)%2 = 0)]
  apply Finset.sum_congr rfl
  intro p _
  change (if (p.1.1+(p.1.2+2)+1)%2 = 0 then w (past p) else -w (past p)) = _
  rw [show (p.1.1+(p.1.2+2)+1)%2 = (p.1.1+p.1.2+1)%2 by omega]
  rfl

end
end KPZ.Triangle
