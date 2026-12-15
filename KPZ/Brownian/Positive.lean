module

public import KPZ.Brownian.Exchange
public import KPZ.Brownian.Mean
public import KPZ.Mixing.Gaussian

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Equilibrium Response

variable {ρ : ProbabilityMeasure Profile} {t : ℝ≥0} {ζ : ℝ} {n : ℕ}

variable {V : ℝ≥0}

theorem second_window (hρ : StationarySlopes ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ m : ℕ, (m:ℝ) ≤ spatialWidth t →
      varianceAt ρ m ≤ B*beta t^2 := by
  obtain ⟨B,hB,h⟩ := stationary_window hρ
  refine ⟨B^2,by positivity,fun t ht m hm => ?_⟩
  have hi : (m:ℤ) ∈ window 0 m := by simp [mem_window]
  have hx : NormBound (stationaryLaw ρ) (walk m) 2 (B*beta t) :=
    ((h t ht m hm).down (by norm_num : (2:ℝ≥0∞) ≤ 4)).mono_ae
      (measurable_walk _).aestronglyMeasurable
      (ae_of_all _ fun w => (le_windowSup _ hi w).trans (le_abs_self _))
  rw [← mul_pow]
  exact hx.square_integral.2

theorem width_upper (hρ : StationarySlopes ρ) (hV : 0 < V)
    (hv : VarianceRate (stationaryLaw ρ) V) : WidthUpper := by
  obtain ⟨B,hB,h⟩ := second_window hρ
  have hV' := NNReal.coe_pos.mpr hV
  have ht := (spatialWidth_tendsto beta_growth).comp
    (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have hs := (variance_limit hv).comp (tendsto_nat_floor_atTop.comp ht)
  refine ⟨4*B/V,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop 2,
    hs.eventually (lt_mem_nhds (half_lt_self hV'))] with n hn hw hm
  change 2 ≤ spatialWidth n at hw
  let m := ⌊spatialWidth n⌋₊
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr (by linarith))
  change (V:ℝ)/2 < varianceAt ρ m / m at hm
  have h₀ := ((lt_div_iff₀ hm').mp hm).le.trans
    (h n (by exact_mod_cast hn) m (Nat.floor_le (by linarith)))
  have h₁ : spatialWidth n ≤ 2*(m:ℝ) := by
    linarith [show spatialWidth n < (m:ℝ)+1 from Nat.lt_floor_add_one _]
  rw [div_mul_eq_mul_div, le_div_iff₀ hV']
  linarith only [h₀,mul_le_mul_of_nonneg_right h₁ hV'.le]

theorem small_mixed (h : MixedScales (stationaryLaw ρ)) (hw : WidthUpper) : SmallMixed ρ := by
  obtain ⟨b,δ,E,hb,hδ,hE,h⟩ := h
  obtain ⟨K,hK,hk⟩ := hw
  intro L hL ε hε
  have hs (a : ℝ) (ha : 0 < a) := (tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,hk,eventually_ge_atTop 1,(hs b hb).eventually_ge_atTop L,
    (hs δ hδ).eventually_ge_atTop (E*(K+1)/ε)] with n hn hk hn' hL' hε'
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hr := Nat.floor_mono (mul_le_mul_of_nonneg_right
    (show L ≤ (n:ℝ)^b from hL') (width_pos_nat hn').le)
  have hi {i : ℤ} (hi : i ∈ window 0 ⌊L * spatialWidth n⌋₊) :=
    mem_window.mpr ((mem_window.mp hi).trans hr)
  intro j k hj hk' hjk I hI z hz p
  apply (hn j k (hi hj) (hi hk') hjk I hI z
    (fun i hi' => ⟨hi (hz i hi').1,(hz i hi').2⟩) p).trans
  rw [div_le_iff₀ (by positivity)]
  change E*(K+1)/ε ≤ (n:ℝ)^δ at hε'
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hε') (sq_nonneg (beta n))
  linarith only [h₁,mul_le_mul_of_nonneg_left hk hE.le]

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped Intrinsic

theorem brownian_of_exchange (hρ : StationarySlopes ρ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (h : LocalExchange ζ) (hl : LowerGrowth ρ) :
    ∃ V : ℝ≥0, 0 < V ∧ VarianceRate (stationaryLaw ρ) V ∧
      ∀ {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw} {ν : FieldLaw}, Converges ρ κ A W σ ν →
        ∃ D : ℝ≥0, 0 < D ∧ Law σ D := by
  have hm := of_exchange hρ hζ hζ' h
  obtain ⟨V,hv⟩ := variance_rate hρ hm
  have hV := hl.positive hv
  have hp := small_mixed hm (width_upper hρ hV hv)
  exact ⟨V,hV,hv,fun hc => Mixing.brownian hρ hc (hp.mean_test hρ hc)⟩

end
end KPZ.Brownian
