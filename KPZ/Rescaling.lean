module

public import KPZ.OnePoint
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

def multiplyLaw (μ : ProbabilityMeasure ℝ) (c : ℝ) :=
  (μ.prod (diracProba c)).map (fun p => p.2 * p.1)

theorem multiplyLaw_continuous :
    Continuous (fun p : ProbabilityMeasure ℝ × ℝ => multiplyLaw p.1 p.2) := by
  have h := (ProbabilityMeasure.continuous_prod (α := ℝ) (β := ℝ)).comp
    (continuous_fst.prodMk (continuous_diracProba.comp continuous_snd))
  exact (ProbabilityMeasure.continuous_map
    (show Continuous (fun p : ℝ × ℝ => p.2 * p.1) by fun_prop)).comp h

theorem multiplyLaw_map {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (f : Ω → ℝ) (hf : Measurable f) (c : ℝ) :
    multiplyLaw (μ.map f) c = μ.map (fun x => c * f x) := by
  apply Subtype.ext
  change (((μ : Measure Ω).map f).prod (Measure.dirac c)).map
    (fun p => p.2 * p.1) = (μ : Measure Ω).map _
  rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) hf]
  rfl

theorem FlatLimit.rescale {u v : ℝ≥0 → ℝ} {a c : ℝ} {ν : ProbabilityMeasure ℝ}
    (h : FlatLimit u a ν) (hu : ∀ᶠ t in atTop, u t ≠ 0)
    (hc : Tendsto (fun t => u t / v t) atTop (𝓝 c)) :
    FlatLimit v (c*a) ν := by
  have eq (t : ℝ≥0) (ht : u t ≠ 0) :
      fluctuation v t = fun ω => (u t / v t) * fluctuation u t ω := by
    funext ω
    unfold fluctuation
    rw [div_mul_div_comm,mul_comm (u t),mul_div_mul_right _ _ ht]
  refine ⟨⟨fun t => (measurable_fluctuation v t).aemeasurable,by fun_prop,?_⟩,h.finite,?_⟩
  · have hw : Tendsto (fun t => (clocks t).toProbabilityMeasure.map (fluctuation u t))
        atTop (𝓝 (ν.map (fun x => a*x))) := h.distribution.tendsto
    have hm := (multiplyLaw_continuous.tendsto _).comp (hw.prodMk_nhds hc)
    simp only [Function.comp_def, multiplyLaw_map _ _ (measurable_fluctuation _ _),
      multiplyLaw_map _ (fun x => a*x) (by fun_prop), ← mul_assoc] at hm
    refine hm.congr' ?_
    filter_upwards [hu] with t ht
    rw [eq t ht]
    rfl
  · intro k
    have hm := (hc.pow k).mul (h.moments k)
    rw [← mul_assoc,← mul_pow] at hm
    refine hm.congr' ?_
    filter_upwards [hu] with t ht
    rw [eq t ht]
    simp_rw [mul_pow,integral_const_mul]

end
end KPZ
