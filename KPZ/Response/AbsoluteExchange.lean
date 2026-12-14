module

public import KPZ.Response.RelativeExchange
public import KPZ.Response.ReferenceBounds
public import KPZ.Response.FlatOscillation

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {N : ℝ≥0} {m R S : ℕ} {g ε B : ℝ}

private theorem small_reference (hm : 0 < m)
    (hb : |flatSecond N (flatLevel 0) (m+m) - flatSecond N (flatLevel 0) m| ≤ 2*m*B) :
    ∃ i ∈ Finset.range m, (Experiment.pair 0 (m+i)).response N ≤ B := by
  have hs : (∑ i ∈ Finset.range m, (Experiment.pair 0 (m+i)).response N) ≤
      ∑ _ ∈ Finset.range m, B := by
    rw [reference_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    linarith [(abs_le.mp hb).2]
  exact Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hm.ne') hs

/-- An admissible singleton with a small response bounds every response
once the relative error times its response is small. -/
theorem RelativeAt.absolute (h : RelativeAt N R g ε)
    (hg : 0 < g) (hε : 0 ≤ ε) (hB : 1 ≤ B) (hsmall : ε * B ≤ 1/8)
    (hm : 0 < m) (hg' : g ≤ m) (hr : 2*m ≤ R)
    (hs : 2*m ≤ S) (hc : (clocks N).real {ω | ¬CommonEnd S ω} ≤ 1/2)
    (hb : |flatSecond N (flatLevel 0) (m+m) - flatSecond N (flatLevel 0) m| ≤ 2*m*B) :
    ExchangeAt N R g (36*ε*B^2) := by
  obtain ⟨i,hi,hub⟩ := small_reference hm hb
  let u := Experiment.pair 0 (m+i)
  have hu : u.Admissible R g := reference_admissible hg' hr hi
  have hu' : u.Admissible S g := reference_admissible hg' hs hi
  change u.response N ≤ B at hub
  have hu₀ := Experiment.response_nonneg (hu.separated hg) N
  have hy : 1/2 ≤ u.merger N := by linarith [Experiment.merger_lower hu' hc]
  have h₀ : ε * (1+u.response N) ≤ 1/4 := by
    have h₁ : 1+u.response N ≤ 2*B := by linarith
    linarith [mul_le_mul_of_nonneg_left h₁ hε]
  have hbound (e : Experiment) (he : e.Admissible R g) : 1+e.response N ≤ 6*B := by
    have hx := Experiment.response_nonneg (he.separated hg) N
    have h₁ := (abs_le.mp (h e u he hu)).2
    have h₂ := mul_le_mul_of_nonneg_left hy hx
    have h₃ := mul_le_mul_of_nonneg_right (e.merger_one N) hu₀
    have h₄ := mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ 1+e.response N)
    linarith only [h₁,h₂,h₃,h₄,hub,hB]
  intro e f he hf
  have hx := Experiment.response_nonneg (hf.separated hg) N
  have hB₀ := zero_le_one.trans hB
  exact (h e f he hf).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul (hbound e he) (hbound f hf) (by positivity) (by positivity)) hε).trans_eq
      (by ring))

open Calibration

variable {ζ K : ℝ}

private theorem reference_scales {t c C H : ℝ} (ht : 1 ≤ t)
    (hc : 0 < c) (hH : 1 ≤ H) (hr : 8*C*H ≤ t^(3*c/4)) :
    1 ≤ H*t^(c/4) ∧ C*t^(-c)*(H*t^(c/4)) ≤ 1/8 ∧
      36*(C*t^(-c))*(H*t^(c/4))^2 = 36*C*H^2*t^(-(c/2)) := by
  have ht₀ := zero_lt_one.trans_le ht
  refine ⟨one_le_mul_of_one_le_of_one_le hH (one_le_rpow ht (by positivity)),?_,?_⟩
  · rw [mul_mul_mul_comm,← rpow_add ht₀,show -c+c/4 = -(3*c/4) by ring,
      rpow_neg ht₀.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  · rw [mul_pow,← rpow_mul_natCast ht₀.le,
      show -(c/2) = -c+c/4*(↑(2:ℕ):ℝ) by push_cast; ring,rpow_add ht₀]
    ring

theorem RelativeExchange.absolute (h : RelativeExchange ζ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (hm : CommonEndpoints ζ) (hf : FlatOscillation) (hg : BetaGrowth)
    (hK : 0 < K) (hw : ∀ᶠ t : ℝ≥0 in atTop, beta t^2 ≤ K*spatialWidth t) :
    ScalarExchange ζ := by
  obtain ⟨a,c,C,ha,hc,hC,h⟩ := h
  obtain ⟨a',d,D,ha',hd,hD,hm⟩ := hm
  obtain ⟨b,H,hb,hH,hf⟩ := hf ((c/2)/4) (by positivity)
  let P := 1+H^2*K
  have hP : 1 ≤ P := le_add_of_nonneg_right (by positivity)
  have hP₀ := zero_lt_one.trans_le hP
  have hs (r : ℝ) (hr : 0 < r) :=
    (tendsto_rpow_atTop hr).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine ⟨a,c/2,36*C*P^2,ha,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h,hm,hf,hw,(spatialWidth_tendsto hg).eventually_ge_atTop 2,
    (hs a ha).eventually_ge_atTop 2,(hs a' ha').eventually_ge_atTop 2,
    (hs b hb).eventually_ge_atTop 2,(hs d hd).eventually_ge_atTop (2*D),
    (hs (3*c/4) (by positivity)).eventually_ge_atTop (8*C*P)]
    with t ht h hm hf hw hw₁ ha₁ ha₂ hb₁ hd₁ hc₁
  have ht₀ := zero_lt_one.trans_le ht
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hp := spatialWidth_pos ht₀
  have ht' : t ≤ t^(1+ζ) := by
    rw [← NNReal.coe_le_coe,NNReal.coe_rpow]
    simpa using rpow_le_rpow_of_exponent_le ht₁ (show 1 ≤ 1+ζ by linarith)
  have ht'' : t^(1+ζ) ≤ t^2 := by
    rw [← NNReal.coe_le_coe,NNReal.coe_rpow,NNReal.coe_pow,← rpow_two]
    exact rpow_le_rpow_of_exponent_le ht₁ (by linarith)
  have hq : D*(t:ℝ)^(-d) ≤ 1/2 := by
    rw [rpow_neg t.coe_nonneg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    change 2*D ≤ (t:ℝ)^d at hd₁
    linarith
  obtain ⟨hm₀,hm₁,hm₂,hr⟩ := reference_window hw₁ (a := a) ha₁
  have hs' := (reference_window hw₁ (a := a') ha₂).2.2.2
  have hosc := hf _ ht' ht'' (2*⌊spatialWidth t⌋₊) (by
    push_cast
    exact mul_le_mul (show 2 ≤ (t:ℝ)^b from hb₁) (Nat.floor_le hp.le)
      (by positivity) (by positivity))
  have href := flat_reference (d := c/2) ht₀ hm₁ hw hK hosc
  rw [show c/2/2 = c/4 by ring] at href
  obtain ⟨h₁,h₂,h₃⟩ := reference_scales (C := C) ht₁ hc hP hc₁
  rw [← h₃]
  refine h.absolute (by positivity) (by positivity) h₁ h₂ hm₀ hm₂ hr hs' (hm.trans hq) ?_
  exact href.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)) (by positivity))

end Response

end
end KPZ
