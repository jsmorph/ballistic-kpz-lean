module

public import KPZ.Drift.Normalized

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Profiles KPZDirectedLandscape Intrinsic Drift Set

variable {f g d : Line} {a b r x y : ℝ}

private theorem sup_approx {ι : Type} [Nonempty ι] {f g : ι → ℝ} (hr : 0 ≤ r)
    (h : ∀ j, |f j - g j| ≤ r) : iSup f ≤ iSup g + r := by
  by_cases hb : BddAbove (range g)
  · refine ciSup_le fun j => ?_
    linarith only [(abs_le.mp (h j)).2,le_ciSup hb j]
  have ha : ¬ BddAbove (range f) := by
    rintro ⟨M,hM⟩
    refine hb ⟨M+r,?_⟩
    rintro _ ⟨j,rfl⟩
    linarith only [(abs_le.mp (h j)).1,show f j ≤ M from hM (mem_range_self j)]
  rw [Real.iSup_of_not_bddAbove ha,Real.iSup_of_not_bddAbove hb,zero_add]
  exact hr

def running (d : Line) (x : ℝ) := ⨆ q : ℚ, d (min x q)

theorem continuous_running (d : Line) : Continuous (running d) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (d.continuous.continuousAt (x := x))
    (ε/4) (by positivity)
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have hb (q : ℚ) : |d (min y q) - d (min x q)| ≤ ε/2 := by
    by_cases hq : (q:ℝ) ≤ min x y
    · rw [min_eq_right (le_min_iff.mp hq).2,min_eq_right (le_min_iff.mp hq).1,sub_self,abs_zero]
      positivity
    have hx := h (x := min x q) (by rw [Real.dist_eq] at hy ⊢; grind)
    have hy' := h (x := min y q) (by rw [Real.dist_eq] at hy ⊢; grind)
    rw [Real.dist_eq] at hx hy'
    rw [abs_lt] at hx hy'
    rw [abs_le]
    constructor <;> linarith
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (b := ε/2) ?_ (by linarith)
  rw [abs_le]
  have hu : running d y ≤ running d x + ε/2 := sup_approx (by positivity) hb
  have hl : running d x ≤ running d y + ε/2 :=
    sup_approx (by positivity) (fun q => by rw [abs_sub_comm]; exact hb q)
  constructor <;> linarith only [hu,hl]

@[fun_prop] theorem measurable_running (x : ℝ) : Measurable (fun d : Line => running d x) :=
  Measurable.iSup fun q : ℚ => ContinuousMap.measurable_eval (min x q)

def finite (d : Line) (x : ℝ) := ∃ r, ∀ z ≤ x, d z ≤ r

theorem running_le_iff (h : finite d x) : running d x ≤ r ↔ ∀ z ≤ x, d z ≤ r := by
  obtain ⟨s,hs⟩ := h
  have hb : BddAbove (range fun q : ℚ => d (min x q)) := by
    refine ⟨s,?_⟩
    rintro _ ⟨q,rfl⟩
    exact hs _ (min_le_left _ _)
  rw [running,ciSup_le_iff hb]
  refine ⟨fun hr z hz => ?_,fun hr q => hr _ (min_le_left _ _)⟩
  have hl : d (min x z) ≤ r :=
    Rat.denseRange_cast.induction_on (p := fun w => d (min x w) ≤ r) z
      (isClosed_le (by fun_prop) continuous_const) hr
  rwa [min_eq_right hz] at hl

theorem le_running (h : finite d y) (hxy : x ≤ y) : d x ≤ running d y :=
  (running_le_iff h).mp le_rfl x hxy

theorem running_eq (h : finite d x) : running d x = ⨆ z : Iic x, d z := by
  let : Nonempty (Iic x) := nonempty_coe_sort.mpr nonempty_Iic
  have hb : BddAbove (range fun z : Iic x => d z) := by
    obtain ⟨s,hs⟩ := h
    exact ⟨s,by rintro _ ⟨z,rfl⟩; exact hs _ z.prop⟩
  apply eq_of_forall_ge_iff
  intro r
  simp [running_le_iff h,ciSup_le_iff hb]

end
end KPZ.Horizon
