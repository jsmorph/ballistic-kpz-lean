module

public import KPZ.Response.NoGap

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

variable {ζ a b c δ σ C K : ℝ} {n R : ℕ} {t : ℝ≥0}

/-- The flat second-moment estimate (plb-step), after subtracting a singleton.
The time parameter is real and the observation sites are integral. -/
def LongStep (ζ : ℝ) : Prop :=
  ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop,
    StepVariation (t^(1+ζ)) ⌊(t:ℝ)^a * spatialWidth t⌋₊
      ((t:ℝ)^(-a)*spatialWidth t) (C*(t:ℝ)^(-c))

def responseScale (t : ℝ≥0) := 1 + beta t^2 / spatialWidth t

theorem scale_one (ht : 0 < t) : 1 ≤ responseScale t :=
  le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (spatialWidth_pos ht).le)

theorem scale_covers (ht : 0 < t) : beta t^2 ≤ responseScale t * spatialWidth t := by
  rw [responseScale,add_mul,div_mul_cancel₀ _ (spatialWidth_pos ht).ne']
  exact le_add_of_nonneg_left (by simpa using (spatialWidth_pos ht).le)

theorem scale_upper (ht : 0 < t) (hu : beta t^2 ≤ K*spatialWidth t) :
    responseScale t ≤ 1 + K := add_le_add le_rfl ((div_le_iff₀ (spatialWidth_pos ht)).mpr hu)

def ScaledStep (ζ : ℝ) : Prop :=
  ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop,
    StepVariation (t^(1+ζ)) ⌊(t:ℝ)^a * spatialWidth t⌋₊
      ((t:ℝ)^(-a)*spatialWidth t) (C*(t:ℝ)^(-c)*responseScale t)

theorem StepVariation.mono {g ε ε' : ℝ} (h : StepVariation t R g ε) (he : ε ≤ ε') :
    StepVariation t R g ε' :=
  fun _ hs _ hI _ hz f _ hj hg => (h _ hs _ hI _ hz f _ hj hg).trans
    (mul_le_mul_of_nonneg_left he zero_le_two)

theorem LongStep.scaled (h : LongStep ζ) : ScaledStep ζ := by
  obtain ⟨a,c,C,ha,hc,hC,h⟩ := h
  refine ⟨a,c,C,ha,hc,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t ht ht₀
  exact ht.mono (le_mul_of_one_le_right (by positivity) (scale_one ht₀))

theorem ScaledStep.uniform (h : ScaledStep ζ) (hK : 0 < K)
    (hw : ∀ᶠ t : ℝ≥0 in atTop, beta t^2 ≤ K*spatialWidth t) : LongStep ζ := by
  obtain ⟨a,c,C,ha,hc,hC,h⟩ := h
  refine ⟨a,c,C*(1+K),ha,hc,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,hw] with t ht ht₀ hu
  exact ht.mono ((mul_le_mul_of_nonneg_left (scale_upper ht₀ hu)
    (by positivity)).trans_eq (mul_right_comm _ _ _))

theorem long_horizon (hζ : 0 < ζ) (hζ' : ζ < 1/2) (hn : 1 ≤ n) :
    ∃ N : ℕ, (n:ℝ)^(1+ζ) ≤ N ∧ N ≤ n^2 ∧ ∃ t : ℝ≥0,
      (n:ℝ≥0) ≤ t ∧ t ≤ 2*n ∧ t^(1+ζ) = N := by
  let N := ⌈(n:ℝ)^(1+ζ)⌉₊
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ)^(1+ζ) ≤ N := Nat.le_ceil _
  have h₂ : N ≤ n^2 := Nat.ceil_le.mpr (by
    rw [Nat.cast_pow,← rpow_two]; exact rpow_le_rpow_of_exponent_le hn₁ (by linarith))
  have h₃ : (N:ℝ) ≤ (2*n:ℝ)^(1+ζ) := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^(1+ζ))).le.trans
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ 2^(1+ζ) by
        simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (show 1 ≤ 1+ζ by linarith)) (by positivity))
    linarith only [one_le_rpow hn₁ (show 0 ≤ 1+ζ by positivity)]
  let t := (N:ℝ≥0)^((1+ζ)⁻¹)
  have hζ₁ : 0 < 1+ζ := by positivity
  have he : t^(1+ζ) = N := by
    unfold t
    rw [← NNReal.rpow_mul,inv_mul_cancel₀ hζ₁.ne',NNReal.rpow_one]
  refine ⟨N,h₁,h₂,t,?_,?_,he⟩
  · rw [← NNReal.rpow_le_rpow_iff hζ₁,he,← NNReal.coe_le_coe]
    simpa using h₁
  · rw [← NNReal.rpow_le_rpow_iff hζ₁,he,← NNReal.coe_le_coe]
    simpa using h₃

theorem gap_radius (hn : 1 ≤ n) (ht : (n:ℝ≥0) ≤ t) (ht' : t ≤ 2*n)
    (hδ : 0 < δ) (ha : 4*δ ≤ a) (hσ : 4*δ ≤ σ) (hw : (n:ℝ)^σ ≤ spatialWidth n) :
    (⌈(t:ℝ)^(-a)*spatialWidth t⌉₊:ℝ) ≤ 3 * spatialWidth n / ((n:ℝ)^δ)^4 := by
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hn' : 0 < (n:ℝ≥0) := by exact_mod_cast hn
  have hnt : (n:ℝ) ≤ t := by exact_mod_cast ht
  have hs := spatialWidth_pos (hn'.trans_le ht)
  have hp := width_pos_nat hn
  have h₁ : spatialWidth t ≤ 2*spatialWidth n := by
    have h := (spatialWidth_ratio hn' ht).1
    rw [NNReal.coe_natCast,div_le_div_iff₀ (hn₀.trans_le hnt) hs] at h
    apply le_of_mul_le_mul_left _ hn₀
    linarith only [h,mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ 2*n by exact_mod_cast ht') hp.le]
  have h₂ : (t:ℝ)^(-a) ≤ (((n:ℝ)^δ)^4)⁻¹ := by
    rw [rpow_neg t.coe_nonneg,← rpow_mul_natCast hn₀.le,← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact (rpow_le_rpow_of_exponent_le hn₁ (show δ*(↑(4:ℕ):ℝ) ≤ a by
      push_cast; linarith)).trans (rpow_le_rpow hn₀.le hnt (by linarith))
  have h₃ : ((n:ℝ)^δ)^4 ≤ spatialWidth n := by
    rw [← rpow_mul_natCast hn₀.le]
    exact (rpow_le_rpow_of_exponent_le hn₁ (show δ*(↑(4:ℕ):ℝ) ≤ σ by
      push_cast; linarith)).trans hw
  apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ (t:ℝ)^(-a)*spatialWidth t)).le.trans
  apply (add_le_add (mul_le_mul h₂ h₁ hs.le (by positivity)) le_rfl).trans
  rw [le_div_iff₀ (by positivity),add_mul,one_mul,mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul]
  linarith only [h₃]

theorem long_gap (hn : 1 ≤ n) (ht : (n:ℝ≥0) ≤ t) (ht' : t ≤ 2*n)
    (hδ : 0 < δ) (ha : 4*δ ≤ a) (hσ : 4*δ ≤ σ) (hw : (n:ℝ)^σ ≤ spatialWidth n)
    (hK : 0 < K) (hk : spatialWidth n ≤ K*beta n^2) :
    √(⌈(t:ℝ)^(-a)*spatialWidth t⌉₊:ℝ) ≤ √(3*K)*beta n/((n:ℝ)^δ)^2 := by
  have hb := beta_pos n
  rw [sqrt_le_iff]
  refine ⟨by positivity,(gap_radius hn ht ht' hδ ha hσ hw).trans ?_⟩
  rw [div_pow,mul_pow,sq_sqrt (by positivity),← pow_mul,show 2*2=4 by rfl,mul_assoc 3]
  gcongr

theorem long_price_error (hn : 1 ≤ n) (ht : (n:ℝ≥0) ≤ t)
    (hδ : 0 < δ) (hb : 0 < b) (hc : b+δ ≤ c) (hC : 0 < C)
    (hR : (R:ℝ) ≤ (n:ℝ)^b * spatialWidth n) :
    2*R*(C*(t:ℝ)^(-c)) ≤ 2*C*spatialWidth n/(n:ℝ)^δ := by
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hp := width_pos_nat hn
  have ht' : (n:ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : (t:ℝ)^(-c) ≤ (n:ℝ)^(-(b+δ)) :=
    (rpow_le_rpow_of_nonpos hn₀ ht' (by linarith)).trans
      (rpow_le_rpow_of_exponent_le hn₁ (by linarith))
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num))
    (mul_le_mul_of_nonneg_left h₁ hC.le) (by positivity) (by positivity))
  rw [rpow_neg hn₀.le,rpow_add hn₀]
  field_simp
  exact le_rfl

theorem scaled_error (hn : 1 ≤ n) (ht : (n:ℝ≥0) ≤ t) (ht' : t ≤ 2*n)
    (hδ : 0 < δ) (hb : 0 < b) (hc : b+δ ≤ c) (hC : 0 < C)
    (hR : (R:ℝ) ≤ (n:ℝ)^b * spatialWidth n) :
    2*R*(C*(t:ℝ)^(-c)*responseScale t) ≤
      8*C*(spatialWidth n+beta n^2)/(n:ℝ)^δ := by
  have hn' : (0:ℝ≥0) < n := by exact_mod_cast hn
  have ht₀ := hn'.trans_le ht
  have hw := width_pos_nat hn
  have htW := spatialWidth_pos ht₀
  have hb₀ := beta_pos n
  have h₁ : beta t ≤ 2*beta n := by
    have hr := beta_ratio hn' ht
    rw [NNReal.coe_natCast,div_le_div_iff₀ (NNReal.coe_pos.mpr ht₀) (beta_pos t)] at hr
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast hn)
    linarith only [hr,mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ 2*n by exact_mod_cast ht') hb₀.le]
  have h₂ : spatialWidth n*responseScale t ≤ 4*(spatialWidth n+beta n^2) := by
    rw [responseScale,mul_add,mul_one,← mul_div_assoc]
    have hw' := spatialWidth_mono hn' ht
    have h₃ : spatialWidth n*beta t^2/spatialWidth t ≤ (2*beta n)^2 := by
      rw [div_le_iff₀ htW,mul_comm _ (spatialWidth t)]
      have := beta_pos t
      gcongr
    linarith
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (long_price_error hn ht hδ hb hc hC hR)
    (zero_le_one.trans (scale_one ht₀))).trans
  rw [div_mul_eq_mul_div,mul_assoc (2*C)]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*C)).trans_eq
    (by ring)) (by positivity)

end Response

end
end KPZ
