module

public import KPZ.Brownian.Unique
public import KPZ.OnePoint.Coefficient

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Equilibrium Drift Intrinsic Geodesics KPZDirectedLandscape

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ} {A₀ W₀ : Curve}
  {σ : LineLaw} {ν Q : FieldLaw}

theorem Converges.canonical (hl : Converges ρ κ A₀ W₀ σ ν) (hρ : StationarySlopes ρ) :
    Brownian.Law σ standardRate := by
  obtain ⟨ζ,hζ,hζ',he⟩ := Encounter.local_exchange Response.Coordinates.Shell.meeting
  obtain ⟨_,_,_,hb⟩ := Brownian.from_local hρ hζ hζ' he
  exact (comparison_rate hρ hb (Flat.identify Triangle.reference hρ) GOE.tracyWidom_tail).2 hl

theorem stationary_limit :
    ∃ σ₀ : LineLaw, Brownian.Law σ₀ standardRate ∧
      ∀ ρ, StationarySlopes ρ → Tendsto (lineLaw ρ) atTop (𝓝 σ₀) := by
  obtain ⟨ρ,hρ⟩ := stationary_slopes
  obtain ⟨_,_,σ₀,_,_,_,h⟩ := subsequence hρ tendsto_id
  have hb := h.canonical hρ
  refine ⟨σ₀,hb,fun ρ hρ => ?_⟩
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨_,_,σ,_,φ,_,hl⟩ := subsequence hρ hk
  rw [← (hl.canonical hρ).unique hb]
  exact ⟨φ,hl.profile⟩

theorem standard_pos : 0 < standardRate := NNReal.coe_pos.mp
  (show (0:ℝ) < 4 * √3 by positivity)

theorem ell_standard : ell standardRate = (12:ℝ)^(1/6:ℝ) := by
  refine (pow_left_inj₀ (ell_pos standard_pos).le (by positivity)
    (by decide : 3 ≠ 0)).mp ?_
  rw [ell_cube,← Real.rpow_mul_natCast (by norm_num)]
  change 4*√3/2 = _
  rw [show (1/6:ℝ)*↑(3:ℕ) = 1/2 by norm_num,← sqrt_eq_rpow,
    show (12:ℝ) = 4*3 by norm_num, sqrt_mul (by norm_num)]
  norm_num
  ring

theorem ell_standard_sq : ell standardRate ^ 2 = cubeScale 12 := by
  rw [ell_standard,← Real.rpow_mul_natCast (by norm_num)]
  norm_num [cubeScale]

end
end KPZ.Profiles
