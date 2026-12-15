module

public import KPZ.JointLaw.Brownian.Right

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {U V : Ω → Line}

def conditions (a d z t : ℝ) (U V : Ω → Line) : Set ((Line × Line) × Ω) :=
  {w | (w.1.2,w.1.1,-U w.2) ∈ leftTest a d z t ∧ w.1.1 ∈ rightTest a d z t (V w.2)}

theorem closed_rightTest (a d z t : ℝ) :
    IsClosed {w : Line × Line | w.1 ∈ rightTest a d z t w.2} := by
  simp only [rightTest,mem_ofPred_eq]
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by unfold Drift.gap;fun_prop) continuous_const

theorem measurable_conditions (a d z t : ℝ) (hU : Measurable U) (hV : Measurable V) :
    MeasurableSet (conditions a d z t U V) :=
  ((leftTest_measurable a d z t).preimage
    (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk (hU.comp measurable_snd).neg))).inter
      ((closed_rightTest a d z t).measurableSet.preimage
        (measurable_fst.fst.prodMk (hV.comp measurable_snd)))

theorem independent_tests (h : Brownian.Law σ 2) (a d z : ℝ) (ht : 0 < t)
    (c u v : Line) :
    let μ := (σ : Measure Line)
    let T := {f | (c,f,-u) ∈ leftTest a d z t}
    μ.real (T ∩ rightTest a d z t v) = μ.real T * μ.real (rightTest a d z t v) := by
  intro μ T
  have hx : z-t ≤ z := by linarith
  have hy : z ≤ z+t := by linarith
  have hi := Jump.independent h (a := ![z-t,z]) (b := ![z,z+t])
    (by intro i;fin_cases i;exact hx;exact hy)
    (by intro i j hij;fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  have hm : MeasurableSet T := (leftTest_measurable _ _ _ _).preimage
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hn : MeasurableSet (rightTest a d z t v) := (closed_rightTest _ _ _ _).measurableSet.preimage
    (measurable_id.prodMk measurable_const)
  have h₁ : Jump.pin (z-t) z ⁻¹' T = T := by
    ext f
    simp only [mem_preimage,T,leftTest,mem_ofPred_eq]
    refine forall_congr' fun s => forall_congr' fun hs => ?_
    have hz : z-s ∈ Icc (z-t) z := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    simp only [barrier,pos,lift,Prod.map_fst,Prod.map_snd,Drift.gap,
      Jump.pin_inside hz,Jump.pin_inside (right_mem_Icc.mpr hx),sub_sub_sub_cancel_right]
  have h₂ : Jump.pin z (z+t) ⁻¹' rightTest a d z t v = rightTest a d z t v := by
    ext f
    simp only [mem_preimage,rightTest,mem_ofPred_eq]
    refine forall_congr' fun s => forall_congr' fun hs => ?_
    have hz : z+s ∈ Icc z (z+t) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    simp only [Drift.gap,Jump.pin_inside hz,Jump.pin_inside (left_mem_Icc.mpr hy),
      sub_self,sub_zero]
  have hj : IndepFun (Jump.pin (z-t) z) (Jump.pin z (z+t)) μ :=
    hi.indepFun (show (0:Fin 2) ≠ 1 by decide)
  have hh := hj.measure_inter_preimage_eq_mul _ _ hm hn
  rw [h₁,h₂] at hh
  simp only [measureReal_def,hh,ENNReal.toReal_mul]

theorem swap_three (μ : Measure Line) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun w : (Ω × Line) × Line => ((w.2,w.1.2),w.1.1))
      ((ν.prod μ).prod μ) ((μ.prod μ).prod ν) :=
  Measure.measurePreserving_swap.comp (((MeasurePreserving.id ν).prod
    Measure.measurePreserving_swap).comp (measurePreserving_prodAssoc _ _ _))

def testError (a t u : ℝ) (n : ℕ) :=
  exp 2 * (16777216*a^3/(√t)^3 + 8*exp (-u)) *
    (exp (-Right.rate * n / 2) + exp (-6*n)) + exp (-6*n)

theorem conditions_bound (h : Brownian.Law σ 2) (ha : 0 < a) (z : ℝ)
    (ht : 0 < t) (hu : 1 ≤ u) (hd : 0 ≤ d) (hh : d*√t*u ≤ 1)
    (hn : Right.clock a 2 n ≤ t) (hU : MeasurePreserving U ν σ)
    (hV : MeasurePreserving V ν σ) :
    (((σ.prod σ : Measure (Line × Line))).prod ν).real (conditions a d z t U V) ≤
      testError a t u n := by
  let μ := (σ : Measure Line)
  let D := (ν.prod μ).prod μ
  let L (w : (Ω × Line) × Line) := (w.1.2,w.2,-U w.1.1)
  have hL : MeasurePreserving L D (triple μ) :=
    (measurePreserving_prodAssoc μ μ μ).comp ((Measure.measurePreserving_swap.prod
      ((Flat.neg_law h).comp hU)).comp (swap_three μ ν))
  let Y (w : (Ω × Line) × Line) := V w.1.1
  have hY : MeasurePreserving Y D μ :=
    hV.comp (measurePreserving_fst.comp measurePreserving_fst)
  let B := {f | 8*n < Right.cost a 2 z n f}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (Right.measurable_cost _ _ _ _)
  let S := (fun w : (Ω × Line) × Line => ((w.2,w.1.2),w.1.1)) ⁻¹' conditions a d z t U V
  let A := L ⁻¹' leftTest a d z t
  have hm := measurable_conditions a d z t hU.measurable hV.measurable
  have hs : MeasurableSet S := hm.preimage (swap_three μ ν).measurable
  have hA : MeasurableSet A := (leftTest_measurable a d z t).preimage hL.measurable
  have hk : MeasurableSet (S \ Y ⁻¹' B) := hs.diff (hB.preimage hY.measurable)
  have he : D.real S ≤ D.real (S \ Y ⁻¹' B) + D.real (Y ⁻¹' B) :=
    (measureReal_mono (show S ⊆ (S \ Y ⁻¹' B) ∪ Y ⁻¹' B from fun _ hx =>
      or_iff_not_imp_right.mpr fun h' => ⟨hx,h'⟩)).trans (measureReal_union_le _ _)
  change ((μ.prod μ).prod ν).real _ ≤ _
  rw [← (swap_three μ ν).measureReal_preimage hm.nullMeasurableSet]
  apply he.trans
  rw [hY.measureReal_preimage hB.nullMeasurableSet]
  refine add_le_add ?_ (Right.cost_tail h ha le_rfl z n)
  let b := exp (-Right.rate * n / 2) + exp (-6*n)
  have ha' : D.real A ≤ exp 2 * (16777216*a^3/(√t)^3 + 8*exp (-u)) :=
    (hL.measureReal_preimage (leftTest_measurable _ _ _ _).nullMeasurableSet).le.trans
      (leftTest_bound h ha z ht hu hd hh)
  apply le_trans _ (mul_le_mul_of_nonneg_right ha' (show 0 ≤ b by unfold b;positivity))
  unfold D
  rw [fiber_real hk,fiber_real hA,← integral_mul_const]
  apply integral_mono (fiber_integrable hk) ((fiber_integrable hA).mul_const b)
  intro w
  dsimp only
  by_cases hw : V w.1 ∈ B
  · have hh' : Prod.mk w ⁻¹' (S \ Y ⁻¹' B) = ∅ := by
      ext f
      exact iff_of_false (fun hf => hf.2 hw) (notMem_empty _)
    rw [hh',measureReal_empty]
    unfold b
    positivity
  apply le_trans (measureReal_mono (preimage_mono sdiff_subset))
  apply (independent_tests h a d z ht w.2 (U w.1) (V w.1)).le.trans
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have hd' := (le_mul_of_one_le_right (show 0 ≤ d*√t by positivity) hu).trans hh
  exact Right.right_bound h ha le_rfl hd hd' hn (not_lt.mp hw)

end
end KPZ.JointLaw.Branch
