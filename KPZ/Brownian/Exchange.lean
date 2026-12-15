module

public import KPZ.Brownian.Doubling
public import KPZ.Intrinsic.Meeting
public import KPZ.Response.FromExchange
public import KPZ.Response.AbsoluteExchange
public import KPZ.Response.LocalTrials

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Equilibrium Response

variable {ρ : ProbabilityMeasure Profile} {t : ℝ≥0} {ζ : ℝ} {n : ℕ}

theorem exchange (hζ : 0 < ζ) (hζ' : ζ < 1/2) (h : LocalExchange ζ) :
    ScaledExchange ζ :=
  (h.trials Centered.tail (by linarith)).relative.scaled hζ hζ' (common_endpoints hζ)
    (flat_oscillation angular_contraction Centered.tail beta_growth superlinear_loss)
    beta_growth

theorem of_exchange (hρ : StationarySlopes ρ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (h : LocalExchange ζ) : MixedScales (stationaryLaw ρ) := by
  have hs := (exchange hζ hζ' h).step hζ hζ' (common_endpoints hζ)
    (flat_oscillation angular_contraction Centered.tail beta_growth superlinear_loss)
    beta_growth
  exact hs.mixed_scales hζ hζ' hρ (transfer hρ hζ) beta_growth (fun _ => gap_control hρ)

theorem variance_of_exchange (hρ : StationarySlopes ρ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (h : LocalExchange ζ) : ∃ V : ℝ≥0, VarianceRate (stationaryLaw ρ) V :=
  variance_rate hρ (of_exchange hρ hζ hζ' h)

def LowerGrowth (ρ : ProbabilityMeasure Profile) : Prop :=
  ∀ δ K : ℝ, 0 < δ → 0 < K → ∃ m : ℕ, 0 < m ∧ K*m*(m:ℝ)^(-δ) < varianceAt ρ m

variable {V : ℝ≥0}

theorem LowerGrowth.positive (h : LowerGrowth ρ) (hv : VarianceRate (stationaryLaw ρ) V) :
    0 < V := by
  rcases (show 0 ≤ V from bot_le).eq_or_lt with rfl|hp
  · obtain ⟨δ,K,hδ,hK,ha⟩ := hv
    obtain ⟨m,hm,hm'⟩ := h δ K hδ hK
    have hh := (abs_le.mp (ha m hm)).2
    rw [NNReal.coe_zero,zero_mul,sub_zero] at hh
    exact False.elim (not_lt.mpr hh hm')
  · exact hp

theorem variance_limit (h : VarianceRate (stationaryLaw ρ) V) :
    Tendsto (fun m : ℕ => varianceAt ρ m / m) atTop (𝓝 (V:ℝ)) := by
  obtain ⟨δ,K,hδ,_,h⟩ := h
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := ((tendsto_rpow_neg_atTop hδ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul K
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hp : 0 < (m:ℝ) := by positivity
  change dist (varianceAt ρ m / m) (V:ℝ) ≤ K*(m:ℝ)^(-δ)
  rw [Real.dist_eq,div_sub' hp.ne',mul_comm (m:ℝ) (V:ℝ),abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_right_comm]
  exact h m hm

end
end KPZ.Brownian
