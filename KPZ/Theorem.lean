module

public import KPZ.OnePoint.Asymptotics
public import KPZ.OnePoint.Coefficient

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Filter Topology Real Asymptotics
open scoped NNReal
noncomputable section

theorem theorem_1_1 : FlatOnePointLaw :=
  Triangle.one_point_of_meeting Response.Coordinates.Shell.meeting

theorem flat_asymptotics :
    ∃ a : ℝ, 0 < a ∧
      TendstoInDistribution (fluctuation cubeScale) atTop (fun x => a*x)
        clocks (GOE.tracyWidom : Measure ℝ) ∧
      (∀ k : ℕ, Tendsto (fun t => ∫ ω, fluctuation cubeScale t ω ^ k ∂clocks t)
        atTop (𝓝 (a^k * moment GOE.tracyWidom k))) ∧
      (∀ p : ℝ, 0 ≤ p → Tendsto (fun t => ∫ ω, |fluctuation cubeScale t ω|^p ∂clocks t)
        atTop (𝓝 (a^p * ∫ x, |x|^p ∂(GOE.tracyWidom : Measure ℝ)))) ∧
      (fun t : ℝ≥0 => mean t - (speed*t + a*moment GOE.tracyWidom 1*cubeScale t))
        =o[atTop] cubeScale ∧
      heightVariance ~[atTop] (fun t => a^2*lawVariance GOE.tracyWidom*(t:ℝ)^(2/3:ℝ)) := by
  obtain ⟨_,a,ν,ha,hν,hv,hl⟩ := theorem_1_1
  obtain rfl := goe_unique GOE.tracyWidom_edge hν
  exact ⟨a,ha,hl.distribution,hl.moments,fun _ hp => hl.absolute_moments ha hp,
    hl.mean_littleO,hl.variance_equivalent ha hv⟩

end
end KPZ
