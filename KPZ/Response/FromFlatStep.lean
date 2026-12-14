module

public import KPZ.Response.StepScales
public import KPZ.Response.FromCentered

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Equilibrium

variable {ρ : ProbabilityMeasure Profile} {ζ δ A C K L H : ℝ}

theorem StepVariation.shrink {N : ℝ≥0} {g ε : ℝ} {R S : ℕ}
    (h : StepVariation N S g ε) (hr : R ≤ S) : StepVariation N R g ε := by
  intro s hs I hI z hz f j hj hg
  have hh {i : ℤ} (hi : i ∈ window 0 R) := mem_window.mpr ((mem_window.mp hi).trans hr)
  exact h _ (hh hs) _ hI _ (fun i hi => ⟨hh (hz i hi).1,(hz i hi).2⟩) _ _ (hh hj) hg

private theorem mixed_cost {n W v ε D R : ℝ} (hn : 0 < n) (hv : 0 < v)
    (hA : 0 < A) (hK : 0 < K) (hH : 0 < H)
    (hw : v^2 ≤ L*W) (he : 2*R*ε ≤ 2*C*W/n^δ)
    (hd : D ≤ H*(√(3*K)*v/(n^δ)^2)) :
    2*R*ε + 8*(A*v*n^δ)*(A*v/(n^δ)^2) + 2*(A*v*n^δ)*D ≤
      (2*C + (8*A^2+2*A*H*√(3*K))*L)*W*n^(-δ) := by
  calc
    _ ≤ 2*C*W/n^δ + 8*(A*v*n^δ)*(A*v/(n^δ)^2) +
        2*(A*v*n^δ)*(H*(√(3*K)*v/(n^δ)^2)) :=
      add_le_add (add_le_add he le_rfl) (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = (2*C*W + (8*A^2+2*A*H*√(3*K))*v^2)/n^δ := by field_simp; ring
    _ ≤ (2*C*W + (8*A^2+2*A*H*√(3*K))*(L*W))/n^δ := by gcongr
    _ = _ := by rw [rpow_neg hn.le]; ring

theorem LongStep.mixed_prices (h : LongStep ζ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (hρ : StationarySlopes ρ) (hd : Diffusive (stationaryLaw ρ))
    (hf : FlatTransfer ρ ζ) (hg : BetaGrowth) (hw : WidthUpper)
    (hL : 0 < L) (hl : ∀ᶠ n : ℕ in atTop, beta n^2 ≤ L*spatialWidth n) :
    MixedPrices (stationaryLaw ρ) := by
  obtain ⟨a,c,C,ha,hc,hC,h⟩ := h
  obtain ⟨e,he,hf⟩ := hf
  obtain ⟨σ,hσ,hw₀⟩ := width_power hg
  obtain ⟨K,hK,hk⟩ := hw
  obtain ⟨H,hH,hh⟩ := hd.increment_moments (stationaryLaw_translate hρ) (m := 2) (by decide)
  let δ := min e (min (a/4) (min (σ/4) (c/2)))
  have hδ : 0 < δ := by unfold δ; positivity
  have he' : δ ≤ e := min_le_left _ _
  have h₁ : 4*δ ≤ a ∧ 4*δ ≤ σ ∧ 2*δ ≤ c := by
    have hδ' : δ ≤ min (a/4) (min (σ/4) (c/2)) := min_le_right _ _
    simp only [le_min_iff] at hδ'
    constructor
    · linarith
    · constructor <;> linarith
  obtain ⟨b,A,hb,hA,hf⟩ := hf δ hδ he'
  let d := min b δ
  have hd : 0 < d := lt_min hb hδ
  have hd₁ : d ≤ δ := min_le_right _ _
  have hd₂ : d ≤ a := by linarith
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨d,δ,2*C + (8*A^2+2*A*H*√(3*K))*L,hd,hδ,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hf,hk,hl,hw₀,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)]
    with n hn hf hk hl hw hn'
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hw₁ := width_pos_nat hn
  have hw₂ := one_le_rpow hn₁ hσ.le
  let R := ⌊(n:ℝ)^d * spatialWidth n⌋₊
  have hR : 0 < R := Nat.le_floor (by
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_rpow hn₁ hd.le) (hw₂.trans hw))
  have hR' : (R:ℝ) ≤ (n:ℝ)^d * spatialWidth n := Nat.floor_le (by positivity)
  obtain ⟨N,hN,hN',t,ht,ht',heq⟩ := long_horizon hζ hζ' hn
  have h₂ := hf N hN hN' R hR (hR'.trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hn₁ (min_le_left b δ)) hw₁.le))
  have h₃ := hT t (hn'.trans ht)
  rw [heq] at h₃
  have ht₀ : (n:ℝ) ≤ t := by exact_mod_cast ht
  have h₄ : R ≤ ⌊(t:ℝ)^a * spatialWidth t⌋₊ :=
    Nat.floor_mono (mul_le_mul ((rpow_le_rpow_of_exponent_le hn₁ hd₂).trans
      (rpow_le_rpow hn₀.le ht₀ ha.le)) (spatialWidth_mono (by exact_mod_cast hn) ht)
      hw₁.le (by positivity))
  have h₅ := long_gap hn ht ht' hδ h₁.1 h₁.2.1 hw hK hk
  have h₆ := long_price_error hn ht hδ hd (by linarith : d+δ ≤ c) hC hR'
  have h₇ := h₂.no_gap hρ (D := H * √(⌈(t:ℝ)^(-a)*spatialWidth t⌉₊:ℝ))
    (fun j s hj => by simpa using hh j s _ hj)
    (by positivity : 0 ≤ C*(t:ℝ)^(-c)) (h₃.shrink h₄)
  intro j s hj hs hjs I hI z hz f
  exact (h₇ j s hj hs hjs I hI z hz f).trans (mixed_cost hn₀ (beta_pos n)
    hA hK hH hl h₆ (mul_le_mul_of_nonneg_left h₅ hH.le))

end Response

namespace Calibration

open Fields Response

variable {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure Equilibrium.Profile}
  {V D : ℝ≥0} {ζ : ℝ}

theorem StandardLaw.flat_law_of_step (h : StandardLaw ν)
    (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (ha : AngularContraction) (hg : BetaGrowth) (hc : Fields.CenteredTail)
    (hV : 0 < V) (hD : (D:ℝ) = 4 * √3) (hρ : StationarySlopes ρ)
    (hζ : 0 < ζ) (hζ' : ζ < 1/2) (he : LongStep ζ) (hj : JointLimits V D) :
    FlatOnePointLaw := by
  have hd : 0 < D := NNReal.coe_pos.mp (by rw [hD]; positivity)
  have hk : LocalKernel 0.99 := local_of_growth ha hc hg (by norm_num)
  have hw := hj.width_upper hV
  have hr := hj.relative_width hV hd hg
  have hs := hr.superlinear ha
  have hp : ProfileMoments ρ := Fields.profile_moments hρ ha hc hg hs
  have hf := hp.diffusive hj hV hd hg
  have ht := stationaryLaw_translate hρ
  obtain ⟨c,hc₀,hc₁,htail⟩ := h.path_cost_tails hν hk
  have h₀ := (diffusive_walk 0).localized (translate_law _) hw hc₀ hc₁ htail
  have h₁ := hf.coding ht hg hw hc₀ hc₁ htail hk ha (hf.localized ht hw hc₀ hc₁ htail) h₀
  have h₂ := h₁.transfer hρ hf hw hr (flat_oscillation ha hc hg hs) hζ
  obtain ⟨L,hL,hl⟩ := hj.width_lower hV hd hg
  have hm := he.mixed_prices hζ hζ' hρ hf h₂ hg hw hL hl
  exact h.flat_law_of_mixing hgoe hν hk hV hD hρ hp hm
    (h₁.endpoint_mixing hρ h₀ hg hL hl) hj

end Calibration

end
end KPZ
