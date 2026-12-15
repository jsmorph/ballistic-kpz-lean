module

public import KPZ.StationaryLimit.Mean
public import KPZ.StationaryLimit.Factor

@[expose] public section

namespace KPZ.StationaryLimit

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Calibration Fields Profiles Interpolation
open Response (VarianceRate stationaryLaw NormBound)
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {V D : ℝ≥0} {m : ℕ}

/-- The increments Xₘ([a,b]) from the separation and conditional-mean tests. -/
def interval (ρ : ProbabilityMeasure Profile) (m : ℕ) (a b : ℝ) (w : Profile) :=
  (value ⌊m*b⌋ w - value ⌊m*a⌋ w) / c ρ m

theorem interval_eq (ρ : ProbabilityMeasure Profile) (m : ℕ) (a b : ℝ) (w : Profile) :
    interval ρ m a b w = (√m / c ρ m) * (rescaled m w (mesh m b) - rescaled m w (mesh m a)) := by
  rcases eq_or_ne m 0 with h|h
  · simp [interval,h]
  have hm : 0 < m := Nat.pos_of_ne_zero h
  rw [interval,mesh,mesh,grid hm,grid hm]
  have hp : 0 < √(m:ℝ) := by positivity
  rw [← sub_div]
  field_simp

def factor (V : ℝ≥0) := (√(2*(V:ℝ)/π))⁻¹

theorem factor_limit (hρ : StationarySlopes ρ) (hV : 0 < V)
    (hv : VarianceRate (stationaryLaw ρ) V) :
    Tendsto (fun m : ℕ => √m / c ρ m) atTop (𝓝 (factor V)) := by
  have hp := NNReal.coe_pos.mpr hV
  simpa only [inv_div,factor] using (c_limit hρ hV hv).inv₀ (by positivity)

theorem interval_bound (hρ : StationarySlopes ρ) (hV : 0 < V)
    (hv : VarianceRate (stationaryLaw ρ) V) (a b : ℝ) :
    ∃ C : ℝ, ∀ᶠ m in atTop, NormBound (ρ : Measure Profile) (interval ρ m a b) 2 C := by
  obtain ⟨A,ha⟩ := moving_bound hρ hV hv (mesh_limit a) 2 (by norm_num) (by norm_num)
  obtain ⟨B,hb⟩ := moving_bound hρ hV hv (mesh_limit b) 2 (by norm_num) (by norm_num)
  refine ⟨(factor V+1)*(B+A),?_⟩
  filter_upwards [ha,hb,(factor_limit hρ hV hv).eventually
    (gt_mem_nhds (lt_add_one _))] with m ha hb ht
  have h := hb.sub ha (by norm_num)
  have hc := div_nonneg (sqrt_nonneg (m:ℝ)) (c_nonneg ρ m)
  refine ((h.const_mul hc).mono (mul_le_mul_of_nonneg_right ht.le h.nonneg)).congr ?_
  exact ae_of_all _ fun w => (interval_eq ρ m a b w).symm

variable {ι : Type} [Fintype ι]

theorem interval_limit (hρ : StationarySlopes ρ) (hV : 0 < V) (hv : VarianceRate (stationaryLaw ρ) V)
    (hb : Brownian.Law σ V) (l r : ι → ℝ) :
    TendstoInDistribution (fun m w i => interval ρ m (l i) (r i) w) atTop
      (fun f i => factor V * Drift.gap (l i) (r i) f)
      (fun _ => (ρ : Measure Profile)) (σ : Measure Line) := by
  let F : C((ℝ × (ι → ℝ) × (ι → ℝ)) × Line,ι → ℝ) :=
    ⟨fun p i => p.1.1 * (p.2 (p.1.2.2 i) - p.2 (p.1.2.1 i)),by fun_prop⟩
  have he (x : ι → ℝ) : Tendsto (fun m i => mesh m (x i)) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => mesh_limit _
  have ht := moving (law_limit hρ hV hv hb) (rescaled_law ρ) F
    ((factor_limit hρ hV hv).prodMk_nhds ((he l).prodMk_nhds (he r)))
  exact ht.congr (fun m => ae_of_all _ fun w => funext fun i => (interval_eq ρ m _ _ w).symm)
    EventuallyEq.rfl

end
end KPZ.StationaryLimit
