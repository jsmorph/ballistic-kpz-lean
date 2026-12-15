module

public import KPZ.OnePoint.Coefficient
public import KPZ.ResponseTilt.Limit

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Filter Topology Response ResponseTilt
open scoped NNReal
noncomputable section

theorem height_coefficient :
    ∃ (ρ : ProbabilityMeasure Equilibrium.Profile) (V : ℝ≥0) (κ a : ℝ),
      StationarySlopes ρ ∧ 0 < V ∧ 0 < κ ∧ 0 < a ∧
      Tendsto (fun m : ℕ => variance (walk m) (stationaryLaw ρ) / m) atTop (𝓝 (V:ℝ)) ∧
      Tendsto (fun n : ℕ => deriv (deriv (expectedGain V n)) 0 / n) atTop (𝓝 κ) ∧
      a^3 = κ * (V:ℝ)^2 / 8 ∧ FlatLimit cubeScale a GOE.tracyWidom := by
  obtain ⟨ρ,hρ⟩ := stationary_slopes
  obtain ⟨V,κ,a,hV,hκ,ha,he,hv,hk,_,_,hl⟩ := theorem_39_1 hρ
  exact ⟨ρ,V,κ,a,hρ,hV,hκ,ha,hv,hk.congr fun n => by rw [response_eq hV],he,hl⟩

end
end KPZ
