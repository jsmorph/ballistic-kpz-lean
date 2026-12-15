module

public import KPZ.Profiles.Interpolation
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
noncomputable section

def dilation (a b : ℝ) (f : Line) : Line :=
  ⟨fun x => a * f (b*x),by fun_prop⟩

@[simp] theorem dilation_apply (a b : ℝ) (f : Line) (x : ℝ) :
    dilation a b f x = a * f (b*x) := rfl

theorem continuous_dilation_joint :
    Continuous (fun p : Line × ℝ × ℝ => dilation p.2.1 p.2.2 p.1) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.snd.fst.mul
    (continuous_fst.fst.eval (continuous_fst.snd.snd.mul continuous_snd))

@[fun_prop] theorem continuous_dilation (a b : ℝ) : Continuous (dilation a b) :=
  continuous_dilation_joint.comp (continuous_id.prodMk (continuous_const (y := (a,b))))

theorem continuous_dilation_law :
    Continuous (fun p : LineLaw × ℝ × ℝ => p.1.map (dilation p.2.1 p.2.2)) := by
  have h := (ProbabilityMeasure.continuous_prod (α := Line) (β := ℝ × ℝ)).comp
    (continuous_fst.prodMk (continuous_diracProba.comp continuous_snd))
  refine ((ProbabilityMeasure.continuous_map continuous_dilation_joint).comp h).congr ?_
  intro p
  apply ProbabilityMeasure.toMeasure_injective
  change (((p.1 : Measure Line).prod (Measure.dirac p.2)).map
    (fun q => dilation q.2.1 q.2.2 q.1)) = (p.1 : Measure Line).map _
  rw [Measure.prod_dirac,Measure.map_map continuous_dilation_joint.measurable (by fun_prop)]
  rfl

theorem tendsto_dilation {ι : Type*} {l : Filter ι} {μ : ι → LineLaw} {ν : LineLaw}
    {a b : ι → ℝ} (hμ : Tendsto μ l (𝓝 ν)) (ha : Tendsto a l (𝓝 1))
    (hb : Tendsto b l (𝓝 1)) :
    Tendsto (fun n => (μ n).map (dilation (a n) (b n))) l (𝓝 ν) := by
  have he : ν.map (dilation 1 1) = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, show dilation 1 1 = id by ext f x; simp,Measure.map_id]
  have h := (continuous_dilation_law.tendsto _).comp (hμ.prodMk_nhds (ha.prodMk_nhds hb))
  simpa only [Function.comp_def,he] using h

end

end KPZ.Profiles
