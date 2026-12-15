module

public import KPZ.Schur.Adjacent

@[expose] public section

namespace KPZ.Schur

open MeasureTheory Real Matrix Set Triangle
open scoped NNReal
noncomputable section

variable {n m : ℕ} {u : ℝ}

open Laguerre

theorem short_row {y : Row (m+1)} (hy : y ∈ Ordered (m+1) u)
    (h : ∀ z ∈ Ordered m u, arm u z =
      (columns (fun i : Fin m => reflected u i.val) z).det) :
    (∫ z in Short y, exp ((∑ i, z i)/2) * arm u z) =
      (columns (middle u) y).det := by
  have he := integral_columns (f := fun i : Fin m => reflected u i.val)
    (fun _ => continuous_reflected _ _) (w := fun _ x => exp (x/2)) (fun _ => by fun_prop)
    (fun i => y i.castSucc) (fun i => y i.succ)
  refine Eq.trans ?_ (he.trans ?_)
  · apply setIntegral_congr_fun (measurable_short _)
    intro z hz
    simp only [h z (ordered_short hy hz),Finset.sum_div,Real.exp_sum]
  rw [det_head _ (fun _ => rfl)]
  congr 1
  ext i j
  exact rise_interval (hy.1 j.castSucc_le_succ) _ _

theorem same_row {x : Row (m+1)} (hx : x ∈ Ordered (m+1) u)
    (h : ∀ z ∈ Ordered m u, arm u z =
      (columns (fun i : Fin m => reflected u i.val) z).det) :
    arm u x = exp ((∑ i, x i)/2) * (columns (lastRow u) x).det := by
  rw [arm_succ]
  congr 1
  have he := integral_columns (continuous_middle (m := m) u)
    (w := fun _ t => exp (-t)) (fun _ => by fun_prop) x
    (fun i => Fin.snoc (α := fun _ => ℝ) x u i.succ)
  refine Eq.trans ?_ (he.trans ?_)
  · apply setIntegral_congr_fun (measurable_same _ _)
    intro y hy
    simp only [short_row (ordered_same hx hy) h,← Finset.sum_neg_distrib,Real.exp_sum]
  apply det_tail
  · intro i
    simp only [Matrix.of_apply,Fin.succ_last,Fin.snoc_last,columns]
    rw [last_interval (hx.2 _).2,lastRow_end,sub_zero]
  · intro i j
    simp only [Matrix.of_apply,Fin.succ_castSucc,Fin.snoc_castSucc,columns]
    exact last_interval (hx.1 j.castSucc_le_succ) _ _

theorem arm_det {x : Row m} (hx : x ∈ Ordered m u) :
    arm u x = (columns (fun i : Fin m => reflected u i.val) x).det := by
  induction m with
  | zero => rw [arm_zero,det_isEmpty]
  | succ m ih =>
    exact (same_row hx (fun _ hz => ih hz)).trans (det_reflected u x)

end
end KPZ.Schur
