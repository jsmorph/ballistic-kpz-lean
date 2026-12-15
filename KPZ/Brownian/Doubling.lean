module

public import KPZ.Brownian.Dyadic
public import KPZ.Brownian.Second

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Equilibrium Response

variable {ρ : ProbabilityMeasure Profile} {t : ℝ≥0} {ζ : ℝ} {n : ℕ}

theorem mixed (hρ : StationarySlopes ρ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (h : LongStep ζ) : MixedScales (stationaryLaw ρ) :=
  h.mixed_scales hζ hζ' hρ (transfer hρ hζ) beta_growth (fun _ => gap_control hρ)

theorem dyadic_variance (hρ : StationarySlopes ρ) (hm : MixedScales (stationaryLaw ρ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, varianceAt ρ (2^k) ≤ B*(2:ℝ)^k := by
  obtain ⟨b,δ,E,hb,hδ,hE,hm⟩ := hm
  obtain ⟨K,hK,hl⟩ := lower_second hρ
  apply dyadic_bound (nonneg ρ) (show 0 < 2*E*(2+K) by positivity) hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  have ht := (tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1,ht.eventually_ge_atTop 2]
    with m hm hm' hb'
  obtain ⟨n,hmn,hw,hw'⟩ := nearby_width hm'
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hn := hm'.trans hmn
  have ht' := (show 2 ≤ (m:ℝ)^b from hb').trans
    (rpow_le_rpow (Nat.cast_nonneg m) hmn' hb.le)
  have hR : m+m ≤ ⌊(n:ℝ)^b*spatialWidth n⌋₊ := Nat.le_floor (by
    rw [Nat.cast_add, ← two_mul]
    exact mul_le_mul ht' hw (by positivity) (by linarith))
  have hv := hl n (by exact_mod_cast hn) m hm' hw' (by linarith [width_pos_nat hn])
  have he := (abs_le.mp ((hN n (hm.trans hmn)).moments (walk_two hρ)
    (stationaryLaw_translate hρ) hR)).2
  have h₁ : spatialWidth n + beta n^2 ≤ (2+K)*((m:ℝ)+varianceAt ρ m) := by
    linarith only [hw',hv,nonneg ρ m,show 0 ≤ K*m by positivity]
  have h₂ : 0 < (m:ℝ) := by exact_mod_cast hm'
  have h₃ : 2 * (E*(spatialWidth n + beta n^2)/(n:ℝ)^δ) ≤
      2*E*(2+K)*((m:ℝ)+varianceAt ρ m)/(m:ℝ)^δ := by
    rw [← mul_div_assoc,← mul_assoc,mul_assoc (2*E)]
    have := nonneg ρ m
    gcongr
  unfold varianceAt at *
  linarith only [he,h₃]

theorem variance_upper (hρ : StationarySlopes ρ) (hm : MixedScales (stationaryLaw ρ)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, beta n ^ 2 ≤ L * spatialWidth n := by
  obtain ⟨B,hB,h⟩ := dyadic_variance hρ hm
  obtain ⟨K,hK,hl⟩ := lower_second hρ
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have ht := (spatialWidth_tendsto beta_growth).comp
    (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  refine ⟨K*B,mul_pos hK hB,?_⟩
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop ((2:ℝ)^N)]
    with n hn hw
  change (2:ℝ)^N ≤ spatialWidth n at hw
  obtain ⟨k,h₁,h₂⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hw) (by norm_num : (1:ℝ) < 2)
  have hk : N ≤ k := by
    have hlt := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (hw.trans_lt h₂)
    omega
  rw [pow_succ, mul_comm] at h₂
  have h₃ := hl n (by exact_mod_cast hn) (2^k) (by positivity)
    (by push_cast; exact h₂.le) (by push_cast; linarith [width_pos_nat hn])
  rw [mul_assoc]
  exact h₃.trans (mul_le_mul_of_nonneg_left ((hN k hk).trans
    (mul_le_mul_of_nonneg_left h₁ hB.le)) hK.le)

theorem variance_rate (hρ : StationarySlopes ρ) (hm : MixedScales (stationaryLaw ρ)) :
    ∃ V : ℝ≥0, VarianceRate (stationaryLaw ρ) V := by
  have hp : ProfileMoments ρ := profile_moments hρ angular_contraction Centered.tail beta_growth superlinear_loss
  obtain ⟨L,hL,hl⟩ := variance_upper hρ hm
  exact (hm.mixed_prices hL hl).variance_rate beta_growth
    (hp.diffusive_of_bound beta_growth ⟨L,hL,hl⟩) (stationaryLaw_translate hρ)

end
end KPZ.Brownian
