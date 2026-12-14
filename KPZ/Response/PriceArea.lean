module

public import KPZ.Response.GapEndpoints

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace PriceArea

def excess (x b : ℝ) := if 0 ≤ b then max (x-b) 0 else max (b-x) 0

theorem nonneg (x b : ℝ) : 0 ≤ excess x b := by unfold excess; split <;> simp

theorem upper (x b : ℝ) : excess x b ≤ |x| := by
  unfold excess
  split
  · exact max_le (by linarith [le_abs_self x]) (abs_nonneg _)
  · exact max_le (by linarith [neg_le_abs x]) (abs_nonneg _)

theorem max_eq (a d b : ℝ) :
    max a (d+b) = excess (a-d) b + if 0 ≤ b then d+b else a := by
  unfold excess
  split
  · rw [max_add,zero_add,show a-d-b+(d+b)=a by ring]
  · rw [max_add,zero_add,show b-(a-d)+a=d+b by ring,max_comm]

theorem area (x : ℝ) : Integrable (excess x) volume ∧ (∫ b, excess x b) = x^2/2 := by
  rcases le_total 0 x with hx|hx
  · have he : excess x = (Set.Icc 0 x).indicator (fun b => x-b) := by
      funext b
      by_cases h : b ∈ Set.Icc 0 x
      · rw [Set.indicator_of_mem h,excess,ite_eq_left h.1,max_eq_left (sub_nonneg.mpr h.2)]
      · rw [Set.indicator_of_notMem h,excess]
        simp only [Set.mem_Icc] at h
        split <;> apply max_eq_right <;> grind
    rw [he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx]
    constructor
    · exact (integrable_indicator_iff measurableSet_Icc).mpr
        ((continuous_const.sub continuous_id).integrableOn_Icc)
    · rw [intervalIntegral.integral_sub (g := fun z => z) (continuous_const.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,
        smul_eq_mul,integral_id]
      ring
  · have he : excess x = (Set.Ico x 0).indicator (fun b => b-x) := by
      funext b
      by_cases h : b ∈ Set.Ico x 0
      · rw [Set.indicator_of_mem h,excess,ite_eq_right h.2.not_ge,max_eq_left (sub_nonneg.mpr h.1)]
      · rw [Set.indicator_of_notMem h,excess]
        simp only [Set.mem_Ico] at h
        split <;> apply max_eq_right <;> grind
    rw [he,integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx]
    constructor
    · exact (integrable_indicator_iff measurableSet_Ico).mpr
        ((continuous_id.sub continuous_const).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    · rw [intervalIntegral.integral_sub (f := fun z => z) (continuous_id.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,
        smul_eq_mul,integral_id]
      ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}

theorem excess_integrable (hm : Measurable f) (hi : Integrable f μ) (b : ℝ) :
    Integrable (fun ω => excess (f ω) b) μ := by
  have he : Measurable (fun ω => excess (f ω) b) := by
    by_cases hb : 0 ≤ b <;> simp only [excess,hb,ite_true,ite_false] <;> fun_prop
  apply hi.abs.mono' he.aestronglyMeasurable
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (nonneg _ _)]
    exact upper _ _

def meanExcess (μ : Measure Ω) (f : Ω → ℝ) (b : ℝ) := ∫ ω, excess (f ω) b ∂μ

theorem mean_area [IsFiniteMeasure μ] (hm : Measurable f) (hi : MemLp f 2 μ) :
    Integrable (meanExcess μ f) volume ∧
      (∫ b, meanExcess μ f b) = (∫ ω, f ω ^ 2 ∂μ) / 2 := by
  let F := fun b : ℝ => fun ω => excess (f ω) b
  have hmF : Measurable (Function.uncurry F) := by
    simp only [F,excess]
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (((hm.comp measurable_snd).sub measurable_fst).sup measurable_const)
      ((measurable_fst.sub (hm.comp measurable_snd)).sup measurable_const)
  have hF : Integrable (Function.uncurry F) (volume.prod μ) := by
    rw [integrable_prod_iff' hmF.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun ω => (area (f ω)).1,?_⟩
    simp only [Function.uncurry,F,Real.norm_of_nonneg (nonneg _ _),(area _).2]
    exact hi.integrable_sq.div_const _
  refine ⟨hF.integral_prod_left,?_⟩
  change (∫ b, ∫ ω, F b ω ∂μ) = _
  rw [integral_integral_swap hF]
  simp only [F,(area _).2,integral_div]

end PriceArea

end Response

end
end KPZ
