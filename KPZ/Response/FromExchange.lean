module

public import KPZ.Response.ReferenceBounds
public import KPZ.Response.FromFlatStep

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

variable {ζ K : ℝ}

theorem CommonEnd.shrink {ω : Slice} {R S : ℕ} (h : CommonEnd S ω) (hr : R ≤ S) :
    CommonEnd R ω := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,fun i hi => hz i (mem_window.mpr ((mem_window.mp hi).trans hr))⟩

theorem ScaledExchange.step (h : ScaledExchange ζ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (hm : CommonEndpoints ζ) (hf : FlatOscillation) (hg : BetaGrowth) :
    ScaledStep ζ := by
  obtain ⟨a,c,C,ha,hc,hC,h⟩ := h
  obtain ⟨a',d,D,ha',hd,hD,hm⟩ := hm
  obtain ⟨b,H,hb,hH,hf⟩ := hf (d/4) (by positivity)
  let r := min a a'
  have hr : 0 < r := lt_min ha ha'
  have hr₁ : r ≤ a := min_le_left _ _
  have hr₂ : r ≤ a' := min_le_right _ _
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hs (e : ℝ) (he : 0 < e) := (tendsto_rpow_atTop he).comp ht
  refine ⟨r,min c (d/2),4*C+2*D*H^2,hr,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h,hm,hf,(spatialWidth_tendsto hg).eventually_ge_atTop 2,
    (hs r hr).eventually_ge_atTop 2,(hs b hb).eventually_ge_atTop 2,
    (hs d hd).eventually_ge_atTop (2*D)]
    with t ht h hm hf hw₁ hr hb hd'
  have ht₀ := zero_lt_one.trans_le ht
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hp := spatialWidth_pos ht₀
  have h₁ := fun {x : ℝ} (hx : r ≤ x) =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le ht₁ hx) hp.le)
  have h₂ := h.shrink (h₁ hr₁) (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le ht₁ (neg_le_neg hr₁)) hp.le)
  have h₃ : (clocks (t^(1+ζ))).real {ω | ¬CommonEnd ⌊(t:ℝ)^r*spatialWidth t⌋₊ ω} ≤
      D*(t:ℝ)^(-d) := by
    apply le_trans _ hm
    exact measureReal_mono (fun _ hω he => hω (he.shrink (h₁ hr₂))) (measure_ne_top _ _)
  have ht' : t ≤ t^(1+ζ) := by
    rw [← NNReal.coe_le_coe,NNReal.coe_rpow]
    simpa using rpow_le_rpow_of_exponent_le ht₁ (show 1 ≤ 1+ζ by linarith)
  have ht'' : t^(1+ζ) ≤ t^2 := by
    rw [← NNReal.coe_le_coe,NNReal.coe_rpow,NNReal.coe_pow,← rpow_two]
    exact rpow_le_rpow_of_exponent_le ht₁ (by linarith)
  have h₄ : D*(t:ℝ)^(-d) ≤ 1/2 := by
    rw [rpow_neg t.coe_nonneg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    change 2*D ≤ (t:ℝ)^d at hd'
    linarith
  obtain ⟨h₅,h₆,h₇,h₈⟩ := reference_window hw₁ hr
  have h₉ := hf _ ht' ht'' (2*⌊spatialWidth t⌋₊) (by
    push_cast
    exact mul_le_mul hb (Nat.floor_le hp.le) (by positivity) (by positivity))
  have hw := zero_lt_one.trans_le (scale_one ht₀)
  have hx := h₂.step h₅ h₇ h₈ h₄ h₃ (flat_reference ht₀ h₆ (scale_covers ht₀) hw h₉)
  apply hx.mono
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (exchange_rate ht₁ hC hD (sq_nonneg H)) hw.le)
  exact le_of_eq (by ring)

theorem ScalarExchange.step (h : ScalarExchange ζ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (hm : CommonEndpoints ζ) (hf : FlatOscillation) (hg : BetaGrowth)
    (hK : 0 < K) (hw : ∀ᶠ t : ℝ≥0 in atTop, beta t^2 ≤ K*spatialWidth t) :
    LongStep ζ :=
  (h.scaled.step hζ hζ' hm hf hg).uniform hK hw

end Response

namespace Calibration

open Fields Response

variable {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure Equilibrium.Profile}
  {V D : ℝ≥0} {ζ : ℝ}

theorem StandardLaw.flat_law_of_exchange (h : StandardLaw ν)
    (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (ha : AngularContraction) (hg : BetaGrowth) (hc : Fields.CenteredTail)
    (hV : 0 < V) (hD : (D:ℝ) = 4 * √3) (hρ : StationarySlopes ρ)
    (hζ : 0 < ζ) (hζ' : ζ < 1/2) (he : ScalarExchange ζ) (hm : CommonEndpoints ζ)
    (hj : JointLimits V D) : FlatOnePointLaw := by
  have hd : 0 < D := NNReal.coe_pos.mp (by rw [hD]; positivity)
  obtain ⟨K,_,hK,_,hw⟩ := hj.width_comparison hV hd hg
  have hs := (hj.relative_width hV hd hg).superlinear ha
  have h₁ := he.step hζ hζ' hm (flat_oscillation ha hc hg hs) hg hK
    (hw.mono fun _ h => h.1)
  exact h.flat_law_of_step hgoe hν ha hg hc hV hD hρ hζ hζ' h₁ hj

end Calibration

end
end KPZ
