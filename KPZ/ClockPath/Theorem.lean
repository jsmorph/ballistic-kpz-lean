module

public import KPZ.ClockPath.StrongLaw

@[expose] public section

namespace KPZ.ClockPath

open Intervals MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section

def scaled (i : ℝ≥0 → ℤ) (t : ℝ≥0) (ξ : Timeline) :=
  ((H (i t) t ξ : ℝ) - speed*t) / cubeScale t

theorem scaled_eq (i : ℝ≥0 → ℤ) (t : ℝ≥0) :
    scaled i t = fluctuation cubeScale t ∘ view (i t) t := by
  funext ξ
  simp only [Function.comp_apply,fluctuation,height_view,scaled]

theorem scaled_integral (i : ℝ≥0 → ℤ) (t : ℝ≥0) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ ξ, f (scaled i t ξ) ∂process) = ∫ ω, f (fluctuation cubeScale t ω) ∂clocks t := by
  have h := view_law (i t) t
  rw [scaled_eq,← h.map_eq]
  exact (integral_map h.measurable.aemeasurable
    (hf.comp (measurable_fluctuation cubeScale t)).aestronglyMeasurable).symm

theorem scaled_limit {a : ℝ} (h : FlatLimit cubeScale a GOE.tracyWidom)
    (i : ℝ≥0 → ℤ) :
    TendstoInDistribution (scaled i) atTop (fun x => a*x)
      (fun _ => process) (GOE.tracyWidom : Measure ℝ) := by
  refine ⟨fun t => ?_,by fun_prop,?_⟩
  · rw [scaled_eq]
    exact ((measurable_fluctuation _ _).comp (view_law _ _).measurable).aemeasurable
  refine h.distribution.tendsto.congr fun t => Subtype.ext ?_
  change (clocks t).map (fluctuation cubeScale t) = process.map (scaled i t)
  rw [scaled_eq,← Measure.map_map (measurable_fluctuation _ _) (view_law _ _).measurable,
    (view_law _ _).map_eq]

theorem flat_process :
    0 < speed ∧
    (∀ᵐ ξ ∂process, Dynamics (fun t => history t ξ) ∧
      ∀ j : ℤ, Tendsto (fun t : ℝ => (H j t ξ : ℝ)/t) atTop (𝓝 speed)) ∧
    ∃ a : ℝ, 0 < a ∧ FlatLimit cubeScale a GOE.tracyWidom ∧
      ∀ i : ℝ≥0 → ℤ, TendstoInDistribution (scaled i) atTop (fun x => a*x)
        (fun _ => process) (GOE.tracyWidom : Measure ℝ) ∧
      (∀ k : ℕ, Tendsto (fun t => ∫ ξ, scaled i t ξ ^ k ∂process)
        atTop (𝓝 (a^k * moment GOE.tracyWidom k))) ∧
      (∀ p : ℝ, 0 ≤ p → Tendsto (fun t => ∫ ξ, |scaled i t ξ|^p ∂process)
        atTop (𝓝 (a^p * ∫ x, |x|^p ∂(GOE.tracyWidom : Measure ℝ)))) := by
  obtain ⟨hv,a,ν,ha,hν,_,hl⟩ := theorem_1_1
  obtain rfl := goe_unique GOE.tracyWidom_edge hν
  refine ⟨hv,dynamics_ae.and strong_law,a,ha,hl,fun i => ⟨scaled_limit hl i,?_,?_⟩⟩
  · intro k
    exact (hl.moments k).congr fun t =>
      (scaled_integral i t (fun x => x^k) (by fun_prop)).symm
  · intro p hp
    exact (hl.absolute_moments ha hp).congr fun t =>
      (scaled_integral i t (fun x => |x|^p) (by fun_prop)).symm

end
end KPZ.ClockPath
