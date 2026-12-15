module

public import KPZ.Horizon.Lattice
public import KPZ.Reference.Column

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference

abbrev Double := Rows × Environment

def doubleLaw (a b : Rate) :=
  ((iid (stepLaw a)).prod (iid (stepLaw b))).prod field

instance (a b : Rate) : IsProbabilityMeasure (doubleLaw a b) := by
  unfold doubleLaw
  infer_instance

def next (w : Double) : Double :=
  let x := update (w.1.1,w.2)
  let y := tick (w.1.2,x.2)
  ((x.1,y.1),y.2)

theorem next_law (a b : Rate) :
    MeasurePreserving next (doubleLaw a b) (doubleLaw a b) := by
  let μ := iid (stepLaw a)
  let ν := iid (stepLaw b)
  have h := measurePreserving_prodAssoc μ ν field
  have h₁ := ((MeasurePreserving.id ν).prod (update_law a)).comp (right_first.comp h)
  have h₂ := ((MeasurePreserving.id μ).prod (tick_law b)).comp (right_first.comp h₁)
  exact (h.symm MeasurableEquiv.prodAssoc).comp h₂

def lower (x : Rows) := profile x.1 0
def higher (x : Rows) := joined (lower x) (profile x.2 0)
def increments (x : Rows) : Rows := (x.1,gradient (higher x))

@[fun_prop] theorem measurable_lower : Measurable lower := by unfold lower; fun_prop
@[fun_prop] theorem measurable_higher : Measurable higher := by unfold higher; fun_prop
@[fun_prop] theorem measurable_increments : Measurable increments := by unfold increments; fun_prop

theorem increment_step (x : Rows) (E : Row) :
    let u := swapLayer (x.1,E)
    increments (u.1,(swapLayer (x.2,u.2)).1) =
      ((swapLayer ((increments x).1,E)).1,(swapLayer ((increments x).2,E)).1) := by
  let F := lower x
  let G := profile x.2 0
  let E' := (swapLayer (x.1,E)).2
  have h₁ : (swapLayer (x.1,E)).1 = gradient (forward F E) := by
    simpa only [F,lower,gradient_profile] using step F E
  have h₂ : (swapLayer (x.2,E')).1 = gradient (forward G E') := by
    simpa only [G,gradient_profile] using step G E'
  refine Prod.ext rfl ?_
  change gradient (joined (profile (swapLayer (x.1,E)).1 0)
    (profile (swapLayer (x.2,E')).1 0)) = (swapLayer (gradient (joined F G),E)).1
  rw [h₁,h₂,gradient_joined,step,forward_joined]
  rw [show gradient F = x.1 by simp [F,lower]]

private theorem future_noise (w : Double) (k : ℕ) (i : ℤ) (hi : 0 ≤ i) :
    (next^[k] w).2 i = w.2 (i+k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let v := next^[k] w
    change (tick (v.1.2,(update (v.1.1,v.2)).2)).2 i = _
    rw [tick_other _ (by omega)]
    change (tick (v.1.1,v.2)).2 i = _
    rw [tick_other _ (by omega)]
    exact (ih (i+1) (by omega)).trans (congrArg _ (by push_cast; ring))

private theorem gradient_up (F E : Row) :
    (swapLayer (gradient F,E)).1 = gradient (up F E) := by
  rw [step]
  funext i
  simp [up,gradient]

theorem after_steps (w : Double) (k : ℕ) :
    increments (next^[k] w).1 =
      (gradient (ascend k (lower w.1) w.2),gradient (ascend k (higher w.1) w.2)) := by
  induction k with
  | zero => simp [increments,ascend,lower]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (increment_step (next^[k] w).1 ((next^[k] w).2 0)).trans (by
      rw [future_noise w k 0 le_rfl,zero_add,ih]
      simp only [gradient_up,ascend])

theorem increments_move (x : Rows) (k : ℤ) :
    increments (move k x.1,move k x.2) =
      (move k (increments x).1,move k (increments x).2) := by
  have he (F : Row) : move k (gradient F) = gradient (move k F) := by
    ext j
    simp only [move,gradient]
    rw [show j+k-1 = j-1+k by ring]
  have hm (y : Row) : move k y = gradient (move k (profile y 0)) := by
    rw [← he,gradient_profile]
  refine Prod.ext rfl ?_
  simp only [increments,higher,lower]
  rw [hm x.1,hm x.2,gradient_joined,move_joined,he]

def shifted (m : ℕ) (k : ℤ) (w : Double) : Rows :=
  (move k (gradient (ascend m (lower w.1) w.2)),
   move k (gradient (ascend m (higher w.1) w.2)))

theorem shifted_law (a b : Rate) (m : ℕ) (k : ℤ) :
    IdentDistrib (shifted m k) (increments ∘ Prod.fst) (doubleLaw a b) (doubleLaw a b) := by
  let g : Rows → Rows := Prod.map (move k) (move k)
  have hg : MeasurePreserving g ((iid (stepLaw a)).prod (iid (stepLaw b)))
      ((iid (stepLaw a)).prod (iid (stepLaw b))) := (move_law _ _).prod (move_law _ _)
  have hp : MeasurePreserving Prod.fst (doubleLaw a b) ((iid (stepLaw a)).prod (iid (stepLaw b))) :=
    measurePreserving_fst
  have hm := hg.comp (hp.comp ((next_law a b).iterate m))
  have he : shifted m k = increments ∘ (g ∘ (Prod.fst ∘ next^[m])) := by
    funext w
    simp only [g,Function.comp_apply,Prod.map,increments_move,after_steps,shifted]
  rw [he]
  refine ⟨(measurable_increments.comp hm.measurable).aemeasurable,
    (measurable_increments.comp hp.measurable).aemeasurable,?_⟩
  rw [← Measure.map_map measurable_increments hm.measurable,
    ← Measure.map_map measurable_increments hp.measurable,hm.map_eq,hp.map_eq]

end
end KPZ.Horizon
