module

public import KPZ.Response.Invariance
public import KPZ.Response.SecondPrices

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {V : ℝ≥0} {ε : ℝ}

private theorem sqrt_radius {n : ℕ} {K : ℝ} (hK : 0 < K)
    (hw : spatialWidth n ≤ K * beta n^2)
    (hr : (powerRadius ε n : ℝ) ≤ 2 * ((n:ℝ)^ε * spatialWidth n)) :
    √(2 * powerRadius ε n : ℝ) ≤ 2 * √K * (n:ℝ)^(ε/2) * beta n := by
  have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
  have he : ((n:ℝ)^(ε/2))^2 = (n:ℝ)^ε := by
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hK.le,he]
  linarith [mul_le_mul_of_nonneg_left hw (rpow_nonneg (Nat.cast_nonneg n) ε)]

private theorem gain_moments (h : Localized (walkLaw V)) (hw : WidthUpper) (hε : 0 < ε) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      let R := powerRadius ε n
      let B := K * (n:ℝ)^(ε/2) * beta n
      NormBound (sampleLaw V n) (gain walk n 0) 6 B ∧
      NormBound (sampleLaw V (n+n : ℕ)) (gain walk (n+n : ℕ) 0) 6 B ∧
      normalNorm V 6 * √(R : ℝ) ≤ B ∧ normalNorm V 4 * √(2*R : ℝ) ≤ B := by
  obtain ⟨C,hC,hg⟩ := h.gain_bound (p := 6) (by norm_num) (by norm_num)
  obtain ⟨L,hL,hl⟩ := hw
  let K := 2 + 2*C + normalNorm V 6 * (2*√L) + normalNorm V 4 * (2*√L)
  have hn6 := normalNorm_nonneg V 6
  have hn4 := normalNorm_nonneg V 4
  have h6 : 0 ≤ normalNorm V 6 * (2*√L) := by positivity
  have h4 : 0 ≤ normalNorm V 4 * (2*√L) := by positivity
  refine ⟨K,by unfold K; linarith,?_⟩
  filter_upwards [hg,tendsto_twice.eventually hg,hl,powerRadius_upper hε,eventually_ge_atTop 1]
    with n h₁ h₂ h₃ h₄ hn
  have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
  have hp := one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) (half_pos hε).le
  have hk : 2*C ≤ K * (n:ℝ)^(ε/2) := le_trans (by unfold K; linarith : 2*C ≤ K)
    (le_mul_of_one_le_right (by unfold K; positivity) hp)
  have hs := sqrt_radius hL h₃ h₄
  refine ⟨h₁.mono (mul_le_mul_of_nonneg_right (by linarith) ha.le),h₂.mono ?_,?_,?_⟩
  · calc
      C * beta (n+n : ℕ) ≤ C * (2*beta n) := by gcongr; exact double_beta hn
      _ = (2*C) * beta n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk ha.le
  · have hs' := (sqrt_le_sqrt (show (powerRadius ε n : ℝ) ≤ 2 * powerRadius ε n by
      linarith [Nat.cast_nonneg (α := ℝ) (powerRadius ε n)])).trans hs
    apply le_trans (mul_le_mul_of_nonneg_left hs' hn6)
    rw [← mul_assoc,← mul_assoc]
    gcongr
    unfold K
    linarith
  · apply le_trans (mul_le_mul_of_nonneg_left hs hn4)
    rw [← mul_assoc,← mul_assoc]
    gcongr
    unfold K
    linarith

private theorem local_errors (h : Localized (walkLaw V)) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      let R := powerRadius ε n
      let D := powerRadius (ε/2) (n+n)
      let δ := 2 * (n:ℝ)^(-4:ℝ) * beta n
      NormBound (sampleLaw V n) (gain walk n 0 - localGain n D (-floorSize n D) 0) 4 δ ∧
      NormBound (sampleLaw V (n+n : ℕ)) (gain walk (n+n : ℕ) 0 -
        localGain (n+n : ℕ) D (-floorSize (n+n) D) 0) 4 δ ∧
      NormBound (sampleLaw V n) (gain walk n 0 - initialOutput walk n R 0) 6 δ ∧
      NormBound (doubleLaw V n) (secondGain n - restrictedSecond n R) 6 δ := by
  have he := half_pos hε
  have he' := (half_lt_self hε).le.trans hε'
  have hl := h.power_error he he'
  have hf := h.initial_error (translate_law V) (walk_integrable V) hε hε'
  filter_upwards [hl,tendsto_twice.eventually hl,hf,h.second_error he he',
    powerRadius_separate hε hε',eventually_gt_atTop 0] with n h₁ h₂ h₃ h₄ hD hn
  have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
  have hs : (n:ℝ)^(-4:ℝ) * beta n ≤ 2 * (n:ℝ)^(-4:ℝ) * beta n := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hs' : ((n+n:ℕ):ℝ)^(-4:ℝ) * beta (n+n:ℕ) ≤ 2 * (n:ℝ)^(-4:ℝ) * beta n := by
    have hb := zero_lt_one.trans_le (beta_one_le ((n+n:ℕ):ℝ≥0))
    have hp := rpow_le_rpow_of_nonpos (by positivity : 0 < (n:ℝ))
      (by exact_mod_cast Nat.le_add_right n n : (n:ℝ) ≤ ((n+n : ℕ):ℝ)) (by norm_num : (-4:ℝ) ≤ 0)
    exact (mul_le_mul hp (double_beta hn) hb.le (by positivity)).trans_eq (by ring)
  have hd := powerRadius_lower (ε/2) (n+n)
  have hr := hd.trans (Nat.cast_le.mpr
    (show powerRadius (ε/2) (n+n) ≤ powerRadius ε n by omega))
  have hi := h₃ _ (powerRadius_lower ε n) 0
  rw [← walk_gain_zero] at hi
  exact ⟨((h₁ _ (powerRadius_double_lower he.le hn)).down (by norm_num)).mono hs,
    ((h₂ _ hd).down (by norm_num)).mono hs', hi.mono hs, (h₄ _ hr).mono hs'⟩

private theorem double_error {K A n : ℝ} (hε : ε ≤ 1) (ha : 0 < A) (hn : 1 ≤ n) :
    220 * (2 * n^(-4:ℝ) * A) * (K * n^(ε/2) * A)^2 ≤
      440 * K^2 * n^(-ε) * A^3 := by
  have hp := zero_lt_one.trans_le hn
  have he : (n^(ε/2))^2 = n^ε := by
    rw [← rpow_mul_natCast hp.le]
    norm_num
  calc
    _ = 440 * K^2 * n^((-4:ℝ) + ε) * A^3 := by
      rw [rpow_add hp,mul_pow,mul_pow,he]
      ring
    _ ≤ _ := by gcongr; linarith

theorem PreservedPrices.finite_double (hp : PreservedPrices V)
    (h : Localized (walkLaw V)) (hw : WidthUpper) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |cutCov V (n+n : ℕ) (powerRadius ε n) - 2*cutCov V n (powerRadius ε n)| ≤
        C * (n:ℝ)^(-ε) * beta n^3 := by
  obtain ⟨ε,C,hε,hε',hC,hp⟩ := hp
  obtain ⟨K,hK,hg⟩ := gain_moments h hw hε
  refine ⟨ε,(384*C + 128*(3*K)^6) + 440*K^2,hε,by positivity,?_⟩
  filter_upwards [hp,hg,local_errors h hε hε',powerRadius_separate hε hε',
    eventually_ge_atTop 1] with n hh h₁ h₂ hd hn
  have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hδ : 2 * (n:ℝ)^(-4:ℝ) * beta n ≤ K * (n:ℝ)^(ε/2) * beta n := by
    have he : (-4:ℝ) ≤ ε/2 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul hK
      (rpow_le_rpow_of_exponent_le hu he) (by positivity) (by linarith)) ha.le
  obtain ⟨hg₁,hg₂,hr₁,hr₂⟩ := h₁
  obtain ⟨hl₁,hl₂,hf,hs⟩ := h₂
  rw [Nat.cast_add (R := ℝ≥0)] at hg₂ hl₂ ⊢
  have hc := cutCov_double hd hh hu ha hC.le hε.le le_rfl (K := K) rfl
    hδ hg₁ hg₂ hl₁ hl₂ hf hs hr₁ hr₂
  rw [add_mul,add_mul]
  exact hc.trans (add_le_add le_rfl (double_error hε' ha hu))

theorem PreservedPrices.limit_double (hp : PreservedPrices V)
    (h : Localized (walkLaw V)) (hw : WidthUpper) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |limitCov V (n+n : ℕ) - 2*limitCov V n| ≤ C * (n:ℝ)^(-ε) * beta n^3 := by
  obtain ⟨ε,C,hε,hC,hf⟩ := hp.finite_double h hw
  obtain ⟨K,hK,hc⟩ := h.cut hw
  refine ⟨ε,C + 18*K,hε,by positivity,?_⟩
  filter_upwards [hf,hc,tendsto_twice.eventually hc,width_double_le_powerRadius hε,
    eventually_gt_atTop 0] with n hh h₁ h₂ hw₂ hn
  have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
  have hb := zero_lt_one.trans_le (beta_one_le ((n+n:ℕ):ℝ≥0))
  have hw := width_pos_nat hn
  have hw' := width_pos_nat (show 0 < n+n by omega)
  have hr := powerRadius_lower ε n
  have hw₁ := (large_radius hn hε.le).trans hr
  have hs := radius_ratio hn hε.le hr
  have he := (h₁ _ hw₁).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have he' : |cutCov V (n+n : ℕ) (powerRadius ε n) - limitCov V (n+n : ℕ)| ≤
      K * (2 * beta n)^3 * (2 * (n:ℝ)^(-ε)) := by
    apply (h₂ _ hw₂).trans
    have hs' : spatialWidth (n+n : ℕ) / powerRadius ε n ≤ 2 * (n:ℝ)^(-ε) := by
      apply le_trans (div_le_div_of_nonneg_right (double_width hn) (by positivity))
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hs (by norm_num)
    gcongr
    exact double_beta hn
  rw [abs_le] at hh he he' ⊢
  constructor <;> linarith

/-- The response estimate (sr-double) follows from (sq-prices), the upper scale
comparison, stationarity, and the two localization estimates (sr-loc). -/
theorem response_double {ρ : ProbabilityMeasure Equilibrium.Profile} (hV : 0 < V)
    (hρ : StationarySlopes ρ) (hp : GaussianPrices ρ V) (hw : WidthUpper)
    (hB : Localized (walkLaw V)) (hH : Localized (stationaryLaw ρ)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |response V (2*n) - 2*response V n| ≤ C * (n:ℝ)^(-ε) * beta n^3 := by
  obtain ⟨ε,C,hε,hC,h⟩ := (hp.preserve hρ hw hB hH).limit_double hB hw
  have hv := NNReal.coe_pos.mpr hV
  refine ⟨ε,C / (V:ℝ)^2,hε,by positivity,?_⟩
  filter_upwards [h] with n hn
  rw [two_mul n,response,response,← mul_div_assoc,← sub_div,abs_div,abs_of_pos (by positivity :
    0 < (V:ℝ)^2)]
  exact (div_le_div_of_nonneg_right hn (by positivity)).trans_eq (by ring)

end Response

end
end KPZ
