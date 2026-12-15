module

public import KPZ.Reference.Exponential

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

def restore (j : ℤ) (w : ℝ × Row) : Row :=
  fun i => if i = j then w.1 else w.2 (if i < j then i else i-1)

theorem restore_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ℤ) :
    MeasurePreserving (restore j) (μ.prod (iid μ)) (iid μ) := by
  have hm : Measurable (restore j) := by
    unfold restore
    exact Measurable.of_eval fun i => Measurable.ite (MeasurableSet.const _)
      measurable_fst ((measurable_pi_apply _).comp measurable_snd)
  refine ⟨hm,?_⟩
  have h := separate_one μ j
  have he : restore j ∘ (fun x : Row => (x j,fun i => x (skip j i))) = id := by
    funext x i
    simp only [Function.comp_apply,restore,id_eq,skip]
    split_ifs <;> first | rfl | exact congrArg x (by omega)
  rw [← h.map_eq,Measure.map_map hm h.measurable,he,Measure.map_id]

theorem replace_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ℤ) :
    MeasurePreserving (fun w : Row × ℝ => Function.update w.1 j w.2)
      ((iid μ).prod μ) (iid μ) := by
  have h := (restore_law μ j).comp (Measure.measurePreserving_swap.comp
    ((measurePreserving_snd.comp (separate_one μ j)).prod (MeasurePreserving.id μ)))
  convert h using 1
  funext w i
  change Function.update w.1 j w.2 i = restore j (w.2,fun k => w.1 (skip j k)) i
  by_cases hi : i = j
  · simp [hi,restore]
  rw [Function.update_of_ne hi,restore,ite_eq_right hi]
  apply congrArg w.1
  unfold skip
  split_ifs <;> omega

theorem replace_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ℤ)
    {f : Row → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ t, f (Function.update x j t) ∂μ ∂iid μ) = ∫⁻ x, f x ∂iid μ := by
  have h := replace_law μ j
  rw [← h.lintegral_comp hf,lintegral_prod _ (by fun_prop)]

def Uses (I : Finset ℤ) (f : Row → ℝ≥0∞) :=
  ∀ x y, Set.EqOn x y I → f x = f y

theorem tilt_rows (a b : Rate) {I : Finset ℤ} {f : Row → ℝ≥0∞} (hf : Measurable f)
    (hs : Uses I f) :
    (∫⁻ x, weight (b.val-a.val) (∑ i ∈ I, x i) * f x ∂iid (stepLaw a)) =
      ENNReal.ofReal (factor a b ^ I.card) * ∫⁻ x, f x ∂iid (stepLaw b) := by
  induction I using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ => f 0 := funext fun x => hs x 0 (by simp)
    rw [he]
    simp
  | @insert j I hj ih =>
    let g (x : Row) := ∫⁻ t, f (Function.update x j t) ∂stepLaw b
    have hg : Measurable g :=
      Measurable.lintegral_prod_right (hf.comp (replace_law (stepLaw b) j).measurable)
    have hu : Uses I g := by
      intro x y hxy
      apply lintegral_congr
      intro t
      apply hs
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simp
      rw [Function.update_of_ne (show i ≠ j by rintro rfl; contradiction),
          Function.update_of_ne (show i ≠ j by rintro rfl; contradiction),hxy hi]
    have he (x : Row) (t : ℝ) :
        (∑ i ∈ insert j I, Function.update x j t i) = t + ∑ i ∈ I, x i := by
      rw [Finset.sum_insert hj,Function.update_self]
      exact congrArg (t+·) (Finset.sum_congr rfl fun i hi =>
        Function.update_of_ne (show i ≠ j by rintro rfl; contradiction) _ _)
    let F := fun x : Row => weight (b.val-a.val) (∑ i ∈ insert j I, x i) * f x
    have hh (x : Row) : (∫⁻ t, F (Function.update x j t) ∂stepLaw a) =
        ENNReal.ofReal (factor a b) * (weight (b.val-a.val) (∑ i ∈ I, x i) * g x) := by
      unfold F
      simp_rw [he x,add_comm _ (∑ i ∈ I, x i),weight_add,mul_assoc]
      rw [lintegral_const_mul _ (by fun_prop),tilt_step a b (f := fun t =>
        f (Function.update x j t)) (by fun_prop),mul_left_comm]
    have hm : Measurable F := by unfold F; fun_prop
    rw [← replace_integral _ j hm]
    simp_rw [hh]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ih hg hu,
      show (∫⁻ x, g x ∂iid (stepLaw b)) = ∫⁻ x, f x ∂iid (stepLaw b) from
        replace_integral _ j hf,Finset.card_insert_of_notMem hj,pow_succ',
      ENNReal.ofReal_mul (factor_pos _ _).le,mul_assoc]

end
end KPZ.Reference
