module

public import KPZ.Response.SpreadRates

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields

namespace Diameter

variable {κ q δ γ α d σ ε η X : ℝ} {N : ℝ≥0}

theorem exponents (hκ : 0 < κ) (hκ' : κ < 1/2) (hq : 1 ≤ q)
    (hd : 0 < d) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ α δ σ ε : ℝ, 0 < α ∧ 0 < δ ∧ 0 < σ ∧ 0 < ε ∧
      δ ≤ 1/2 ∧ 8*δ ≤ α*γ ∧ α+3*δ ≤ κ ∧
      σ ≤ δ ∧ 2*σ ≤ δ*η ∧ 2*ε*q ≤ σ ∧ 2*ε ≤ d := by
  let α := κ/4
  let δ := min (κ/8) (α*γ/8)
  let σ := min δ (δ*η/2)
  let ε := min (σ/(2*q)) (d/2)
  have hq₀ := zero_lt_one.trans_le hq
  have hα : 0 < α := by unfold α; positivity
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hσ : 0 < σ := lt_min hδ (by positivity)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have h₁ : δ ≤ κ/8 := min_le_left _ _
  have h₂ : δ ≤ α*γ/8 := min_le_right _ _
  have h₃ : σ ≤ δ*η/2 := min_le_right _ _
  have h₄ : ε ≤ σ/(2*q) := min_le_left _ _
  have h₅ : ε ≤ d/2 := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h₄
  refine ⟨α,δ,σ,ε,hα,hδ,hσ,hε,?_,?_,?_,min_le_left _ _,?_,?_,?_⟩
  · linarith only [hκ',h₁]
  · linarith only [h₂]
  · unfold α
    linarith only [hκ,h₁]
  · linarith only [h₃]
  · linarith only [h₄]
  · linarith only [h₅]

theorem block_time (hN : 1 ≤ N) (hδ : δ ≤ 1/2) (hX : 4 ≤ (N:ℝ)^δ) :
    1 ≤ N^(1-δ) ∧ (N:ℝ)/↑(N^(1-δ)) = (N:ℝ)^δ ∧ ↑(N^(1-δ)) ≤ (N:ℝ)/4 := by
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn := zero_lt_one.trans_le hN'
  have h : (↑(N^(1-δ)):ℝ) = (N:ℝ)/(N:ℝ)^δ := by
    rw [NNReal.coe_rpow,rpow_sub hn,rpow_one]
  refine ⟨?_,?_,?_⟩
  · rw [← NNReal.coe_le_coe,NNReal.coe_one,NNReal.coe_rpow]
    exact one_le_rpow hN' (by linarith)
  · rw [h,div_div_cancel₀ hn.ne']
  · rw [h]
    exact div_le_div_of_nonneg_left hn.le (by norm_num) hX

theorem choose_panels (hN : 1 ≤ N) (hX : 4 ≤ (N:ℝ)^δ)
    (hα : 0 < α) (hγ : 0 < γ) (hj : 8*δ ≤ α*γ) (hk : α+3*δ ≤ κ) :
    ∃ n : ℕ, 0 < n ∧ ((N:ℝ)^δ)^8 ≤ (n:ℝ)^γ ∧
      ∃ t : ℝ≥0, N^(1-δ) = n*t ∧ (N:ℝ)^δ * ↑(N^(1-κ)) ≤ (t:ℝ) := by
  let n := ⌈(N:ℝ)^α⌉₊
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn := zero_lt_one.trans_le hN'
  have h₁ := one_le_rpow hN' hα.le
  have h₂ : 0 < n := Nat.ceil_pos.mpr (zero_lt_one.trans_le h₁)
  have h₃ : (n:ℝ) ≤ (N:ℝ)^δ * (N:ℝ)^α := by
    apply (Nat.ceil_lt_add_one (zero_le_one.trans h₁)).le.trans
    linarith only [h₁,mul_le_mul_of_nonneg_right hX (zero_le_one.trans h₁)]
  refine ⟨n,h₂,?_,N^(1-δ)/n,(mul_div_cancel₀ _ (by positivity)).symm,?_⟩
  · rw [← rpow_mul_natCast hn.le]
    apply (rpow_le_rpow_of_exponent_le hN' (show δ*(8:ℕ) ≤ α*γ by
      norm_num
      linarith only [hj])).trans
    rw [rpow_mul hn.le]
    exact rpow_le_rpow (by positivity) (Nat.le_ceil _) hγ.le
  · rw [NNReal.coe_rpow,NNReal.coe_div,NNReal.coe_rpow,NNReal.coe_natCast,
      le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans
    rw [← rpow_add hn,← rpow_add hn,← rpow_add hn]
    exact rpow_le_rpow_of_exponent_le hN' (by linarith only [hk])

theorem size_of_parameter (hN : 1 ≤ N) (hδ : δ ≤ 1/2) (hd : 0 < d)
    (he : 2*ε ≤ d) (m : ℕ) (hm : 6 ≤ ε*m) :
    (N:ℝ)^ε ≤ (↑(N^(1-δ)):ℝ)^d ∧ (N:ℝ)^6 ≤ ((N:ℝ)^ε)^m := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  rw [NNReal.coe_rpow,← rpow_mul N.coe_nonneg,← rpow_mul_natCast N.coe_nonneg]
  constructor
  · exact rpow_le_rpow_of_exponent_le hn (by
      linarith only [he,mul_le_mul_of_nonneg_right hδ hd.le])
  · rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hn (by exact_mod_cast hm)

theorem power_large {d : ℝ} (hd : 0 < d) (u : ℝ) :
    ∀ᶠ N : ℝ≥0 in atTop, u ≤ (N:ℝ)^d :=
  ((tendsto_rpow_atTop hd).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)).eventually_ge_atTop u

theorem parameter_bounds {H : ℝ} (hH : 1 ≤ H) (hq : 1 ≤ q) (hε : 0 < ε) (hσ : 0 < σ)
    (he : 2*ε*q ≤ σ) (K : ℝ) :
    ∀ᶠ N : ℝ≥0 in atTop, K ≤ H*((N:ℝ)^ε)^q ∧ H*((N:ℝ)^ε)^q ≤ (N:ℝ)^σ := by
  filter_upwards [power_large hε K,power_large (half_pos hσ) H,eventually_ge_atTop 1]
    with N hN hH' hn
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hu := one_le_rpow hp hε.le
  have hn' := zero_lt_one.trans_le hp
  constructor
  · exact hN.trans (((rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hu hq)).trans
      (le_mul_of_one_le_left (by positivity) hH))
  apply (mul_le_mul_of_nonneg_right hH' (by positivity)).trans
  rw [← rpow_mul hn'.le,← rpow_add hn']
  exact rpow_le_rpow_of_exponent_le hp (by linarith only [he])

variable {s t : ℝ≥0} {c : ℝ}

theorem slack_bound (hs : 1 ≤ s) (ht : X*s ≤ (t:ℝ)) (hc : 0 < c) (hη : 0 < η)
    (hX : 1 ≤ X) (hb : 2 ≤ c*X^η)
    (hg : ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t → c*((t:ℝ)/s)^η ≤ beta t/beta s) :
    s ≤ t ∧ beta s ≤ beta t/2 := by
  have hst := NNReal.coe_le_coe.mp ((le_mul_of_one_le_left s.coe_nonneg hX).trans ht)
  have hs' := NNReal.coe_pos.mpr (zero_lt_one.trans_le hs)
  have hr := hb.trans ((mul_le_mul_of_nonneg_left (rpow_le_rpow
    (zero_le_one.trans hX) ((le_div_iff₀ hs').mpr ht) hη.le) hc.le).trans (hg s t hs hst))
  rw [le_div_iff₀ (beta_pos _)] at hr
  exact ⟨hst,by linarith only [hr]⟩

theorem width_bound {D Y : ℝ} (hs : 1 ≤ s) (ht : s ≤ t) (hc : 0 < c)
    (hY : 0 < Y) (hD : 1 ≤ D) (hd : D ≤ Y) (h : Y^2 ≤ ((t:ℝ)/s)^η)
    (hb : c*((t:ℝ)/s)^η ≤ beta t/beta s) :
    (↑(7*span D s : ℕ):ℝ) ≤ (70/c)/Y * spatialWidth t := by
  have hs' := zero_lt_one.trans_le hs
  have hw := (spatialWidth_ratio hs' ht).2
  have h₁ := (mul_le_mul_of_nonneg_left h hc.le).trans hb
  rw [le_div_iff₀ (beta_pos _)] at h₁
  rw [div_le_div_iff₀ (spatialWidth_pos (hs'.trans_le ht)) (beta_pos _)] at hw
  have h₂ : c*Y^2 * spatialWidth s ≤ spatialWidth t := by
    apply le_of_mul_le_mul_left _ (beta_pos s)
    linarith only [hw,mul_le_mul_of_nonneg_right h₁ (spatialWidth_pos hs').le]
  rw [Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_mul_div,le_div_iff₀ hY,div_mul_eq_mul_div,
    le_div_iff₀ hc]
  have h₃ := (span_size hs hD).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 10)) (spatialWidth_pos hs').le)
  linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (mul_pos hY hc).le]

end Diameter

end Response

end
end KPZ
