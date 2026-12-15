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

/-- Version of the mixed estimate before comparing the two scales. -/
def MixedScales (P : Measure Heights) : Prop :=
  ∃ b δ E : ℝ, 0 < b ∧ 0 < δ ∧ 0 < E ∧ ∀ᶠ n : ℕ in atTop,
    MixedAt P ⌊(n:ℝ)^b * spatialWidth n⌋₊ (E*(spatialWidth n + beta n^2)/(n:ℝ)^δ)

private theorem mixed_cost {n W v ε R : ℝ} (hn : 0 < n)
    (hw : 0 < W) (hA : 0 < A) (hH : 0 < H)
    (he : 2*R*ε ≤ 8*C*(W+v^2)/n^δ) :
    2*R*ε + 8*(A*v*n^δ)*(A*v/(n^δ)^2) + 2*(A*v*n^δ)*(H*v/(n^δ)^2) ≤
      (8*C + 8*A^2 + 2*A*H)*(W + v^2)/n^δ := by
  calc
    _ ≤ 8*C*(W+v^2)/n^δ + 8*(A*v*n^δ)*(A*v/(n^δ)^2) +
        2*(A*v*n^δ)*(H*v/(n^δ)^2) := by gcongr
    _ = (8*C*(W+v^2) + (8*A^2+2*A*H)*v^2)/n^δ := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by
      linarith only [show 0 ≤ (8*A^2+2*A*H)*W by positivity]) (by positivity)

theorem ScaledStep.mixed_scales (h : ScaledStep ζ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (hρ : StationarySlopes ρ) (hf : FlatTransfer ρ ζ) (hg : BetaGrowth)
    (hgap : ∀ a : ℝ, 0 < a →
      ∃ K e : ℝ, 0 < K ∧ 0 < e ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ≥0, (n:ℝ≥0) ≤ t → t ≤ 2*n →
        ∀ j k : ℤ, (k-j).natAbs ≤ ⌈(t:ℝ)^(-a)*spatialWidth t⌉₊ →
        NormBound (stationaryLaw ρ) (increment j k) 2 (K*beta n/(n:ℝ)^e)) :
    MixedScales (stationaryLaw ρ) := by
  obtain ⟨a,c,C,ha,hc,hC,h⟩ := h
  obtain ⟨e,he,hf⟩ := hf
  obtain ⟨σ,hσ,hw₀⟩ := width_power hg
  obtain ⟨H,p,hH,hp,hh⟩ := hgap a ha
  let δ := min e (min a (min (p/2) (c/2)))
  have hδ : 0 < δ := by unfold δ; positivity
  have he' : δ ≤ e := min_le_left _ _
  have h₁ : δ ≤ a ∧ δ ≤ p/2 ∧ δ ≤ c/2 := by
    simpa only [le_min_iff] using (show δ ≤ min a (min (p/2) (c/2)) from min_le_right _ _)
  obtain ⟨b,A,hb,hA,hf⟩ := hf δ hδ he'
  let d := min b δ
  have hd : 0 < d := lt_min hb hδ
  have hd₁ : d ≤ δ := min_le_right _ _
  have hd₂ : d ≤ a := by linarith
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨d,δ,8*C + 8*A^2 + 2*A*H,hd,hδ,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hf,hh,hw₀,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)]
    with n hn hf hh hw hn'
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
  have hβ := beta_pos n
  have h₅ : H*beta n/(n:ℝ)^p ≤ H*beta n/((n:ℝ)^δ)^2 := by
    rw [← rpow_mul_natCast hn₀.le]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact rpow_le_rpow_of_exponent_le hn₁ (by push_cast; linarith)
  have h₆ := scaled_error hn ht ht' hδ hd (by linarith : d+δ ≤ c) hC hR'
  have h₇ := h₂.no_gap hρ (D := H*beta n/((n:ℝ)^δ)^2)
    (fun j s hj => (hh t ht ht' j s hj).mono h₅)
    (mul_nonneg (by positivity : 0 ≤ C*(t:ℝ)^(-c))
      (zero_le_one.trans (scale_one ((show (0:ℝ≥0) < n by exact_mod_cast hn).trans_le ht)))) (h₃.shrink h₄)
  intro j s hj hs hjs I hI z hz f
  exact (h₇ j s hj hs hjs I hI z hz f).trans (mixed_cost hn₀
    hw₁ hA hH h₆)

theorem LongStep.mixed_scales (h : LongStep ζ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (hρ : StationarySlopes ρ) (hf : FlatTransfer ρ ζ) (hg : BetaGrowth)
    (hgap : ∀ a : ℝ, 0 < a →
      ∃ K e : ℝ, 0 < K ∧ 0 < e ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ≥0, (n:ℝ≥0) ≤ t → t ≤ 2*n →
        ∀ j k : ℤ, (k-j).natAbs ≤ ⌈(t:ℝ)^(-a)*spatialWidth t⌉₊ →
        NormBound (stationaryLaw ρ) (increment j k) 2 (K*beta n/(n:ℝ)^e)) :
    MixedScales (stationaryLaw ρ) :=
  h.scaled.mixed_scales hζ hζ' hρ hf hg hgap

theorem MixedScales.mixed_prices {P : Measure Heights} (hm : MixedScales P)
    (hL : 0 < L) (hl : ∀ᶠ n : ℕ in atTop, beta n^2 ≤ L*spatialWidth n) :
    MixedPrices P := by
  obtain ⟨b,δ,E,hb,hδ,hE,hm⟩ := hm
  refine ⟨b,δ,E*(1+L),hb,hδ,by positivity,?_⟩
  filter_upwards [hm,hl] with n h h₁ j k hj hk hjk I hI z hz p
  apply (h j k hj hk hjk I hI z hz p).trans
  rw [rpow_neg (Nat.cast_nonneg _),← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc E,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) hE.le

theorem LongStep.mixed_prices (h : LongStep ζ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (hρ : StationarySlopes ρ) (hd : Diffusive (stationaryLaw ρ))
    (hf : FlatTransfer ρ ζ) (hg : BetaGrowth) (hw : WidthUpper)
    (hL : 0 < L) (hl : ∀ᶠ n : ℕ in atTop, beta n^2 ≤ L*spatialWidth n) :
    MixedPrices (stationaryLaw ρ) := by
  refine (h.mixed_scales hζ hζ' hρ hf hg ?_).mixed_prices hL hl
  intro a ha
  obtain ⟨σ,hσ,hw₀⟩ := width_power hg
  obtain ⟨K,hK,hk⟩ := hw
  obtain ⟨H,hH,hh⟩ := hd.increment_moments (stationaryLaw_translate hρ) (m := 2) (by decide)
  let δ := min (a/4) (σ/4)
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : 4*δ ≤ a := by linarith [show δ ≤ a/4 from min_le_left _ _]
  have h₂ : 4*δ ≤ σ := by linarith [show δ ≤ σ/4 from min_le_right _ _]
  refine ⟨H*√(3*K),δ*2,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hk,hw₀] with n hn hk hw t ht ht' j k hj
  have hx := long_gap hn ht ht' hδ h₁ h₂ hw hK hk
  have hy := mul_le_mul_of_nonneg_left hx hH.le
  rw [← mul_div_assoc,← mul_assoc,← rpow_mul_natCast (Nat.cast_nonneg _)] at hy
  norm_num at hy
  simpa using (hh j k _ hj).mono hy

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
