module

public import KPZ.Response.PowerRadius

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium

def PreservedPrices (V : ℝ≥0) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    PriceComparison (sampleLaw V n) (anchor (output walk n)) (walkLaw V) walk
      (powerRadius ε n) (C * (n : ℝ)^(-(5*ε)) * beta n)

private theorem price_bound {e ε C K : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (he : 5*ε ≤ e) (hε : 5*ε ≤ 1)
    (hC : 0 < C) (hK : 0 < K) (hw : spatialWidth n ≤ K * beta n ^ 2)
    (hc : ((window 0 (powerRadius ε n)).card : ℝ) ≤ 5 * (n:ℝ)^2) :
    3 * (C * (n:ℝ)^(-e) * √(spatialWidth n)) +
      4 * (window 0 (powerRadius ε n)).card * ((n : ℝ)^(-4:ℝ) * beta n) ≤
      (3*C*√K + 20) * (n:ℝ)^(-(5*ε)) * beta n := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
  have hu := sqrt_le_sqrt hw
  rw [sqrt_mul hK.le, sqrt_sq ha.le] at hu
  have h1 := rpow_le_rpow_of_exponent_le hp (neg_le_neg he)
  have h2 := rpow_le_rpow_of_exponent_le hp (show (-2:ℝ) ≤ -(5*ε) by linarith)
  rw [add_mul,add_mul]
  apply add_le_add
  · calc
      _ ≤ 3 * (C * (n:ℝ)^(-(5*ε)) * (√K * beta n)) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 4 * (5 * (n:ℝ)^2) * ((n:ℝ)^(-4:ℝ) * beta n) := by gcongr
      _ = 20 * (n:ℝ)^(-2:ℝ) * beta n := by
        rw [show (-2:ℝ) = 2 + -4 by norm_num,rpow_add (zero_lt_one.trans_le hp),rpow_two]
        ring
      _ ≤ _ := by gcongr

/-- Approximate preservation of Brownian prices, (sr-inv), with a common exponent
for the radius and the fifth root of the error. -/
theorem GaussianPrices.preserve {ρ : ProbabilityMeasure Profile} {V : ℝ≥0}
    (h : GaussianPrices ρ V) (hρ : StationarySlopes ρ) (hw : WidthUpper)
    (hB : Localized (walkLaw V)) (hH : Localized (stationaryLaw ρ)) :
    PreservedPrices V := by
  obtain ⟨d,e,C,hd,he,hC,hp⟩ := h
  obtain ⟨K,hK,hk⟩ := hw
  let ε := min (d/2) (min (e/5) (1/5))
  have hε : 0 < ε := by unfold ε; positivity
  have hεd : ε < d := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd)
  have hεe : 5*ε ≤ e := by
    linarith [show ε ≤ e/5 from (min_le_right _ _).trans (min_le_left _ _)]
  have hε1 : 5*ε ≤ 1 := by
    linarith [show ε ≤ 1/5 from (min_le_right _ _).trans (min_le_right _ _)]
  have hε' : ε ≤ 1 := by linarith
  refine ⟨ε,3*C*√K + 20,hε,hε',by positivity,?_⟩
  have hb := hB.initial_error (translate_law V) (walk_integrable V) hε hε'
  have hs := hH.initial_error (stationaryLaw_translate hρ) (stationaryLaw_integrable hρ) hε hε'
  filter_upwards [hp,hk,hb,hs,hB.gain_integrable,powerRadius_window hε hεd,
    powerRadius_card hε hε',eventually_ge_atTop 1] with n hn hw hi hj hg hr hc hn'
  have hR := powerRadius_lower ε n
  have hi' : InitialError (walkLaw V) walk n (powerRadius ε n) (powerRadius ε n)
      ((n:ℝ)^(-4:ℝ)*beta n) := fun i _ => (hi _ hR i).mean_abs (by norm_num)
  have hj' := initialError_pinned (r := powerRadius ε n)
    (fun i => (hj _ hR i).down (by norm_num))
  exact (hn.preserve hρ hr hg hi' hj').mono le_rfl (price_bound hn' hεe hε1 hC hK hw hc)

end Response

end
end KPZ
