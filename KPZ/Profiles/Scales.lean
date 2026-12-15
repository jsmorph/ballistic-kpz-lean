module

public import KPZ.Profiles.Deterministic
public import KPZ.Gain.Theorem

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

open Comparison.Endpoint Comparison.Shape
variable {f : Line} {z z₁ z₂ : ℝ}

private theorem ratio (hr : 1 ≤ r) (ha : 0 < a)
    (hc : 0 < c₀) (hC : 0 < C) (he : 0 < ε)
    (ha' : a ≤ C*r^(1/2-ε))
    (hL : c₀*(a/r)^(1-ε) ≤ z) (hU : z ≤ C*(a/r)^ε) :
    c₀/C^ε * r^(ε/2)*a ≤ r*z ∧ r*z ≤ C*C^ε * r^(1-ε/2) := by
  have hr' := zero_lt_one.trans_le hr
  have ht : a ≤ C*r^(1/2:ℝ) :=
    ha'.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hr
      (sub_le_self _ he.le)) hC.le)
  have hd : (a/r)^ε ≤ C^ε/r^(ε/2) := by
    have h : a/r ≤ C/r^(1/2:ℝ) := by
      rw [div_le_div_iff₀ hr' (by positivity)]
      apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
      rw [mul_assoc,← rpow_add hr']
      norm_num
    have ht := rpow_le_rpow (by positivity) h he.le
    rwa [div_rpow hC.le (by positivity),← rpow_mul hr'.le,
      show (1/2:ℝ)*ε = ε/2 by ring] at ht
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hL hr'.le)
    rw [rpow_sub (div_pos ha hr'),rpow_one]
    calc
      _ = c₀*a/(C^ε/r^(ε/2)) := by field_simp
      _ ≤ c₀*a/(a/r)^ε := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _ = _ := by field_simp
  apply le_trans (mul_le_mul_of_nonneg_left (hU.trans
    (mul_le_mul_of_nonneg_left hd hC.le)) hr'.le)
  rw [rpow_sub hr',rpow_one]
  exact le_of_eq (by ring)

theorem relative_scales :
    ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧
    ∀ᶠ s : ℝ≥0 in atTop, ∀ t : ℝ≥0, s ≤ t →
      c*((t:ℝ)/s)^η ≤ beta t / beta s ∧ beta t / beta s ≤ C*((t:ℝ)/s)^(1/2-η) ∧
      c*((t:ℝ)/s)^η * (beta t / beta s) ≤ spatialWidth t / spatialWidth s ∧
      spatialWidth t / spatialWidth s ≤ C*((t:ℝ)/s)^(1-η) := by
  obtain ⟨ε,c,C,he,hc,hC,hb,hw,_⟩ := intrinsic_scales
  refine ⟨min c (c/C^ε),max C (C*C^ε),ε/2,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    beta_div_tendsto.eventually_lt_const (angular_contraction.loss_pos zero_lt_one le_rfl)]
    with s hs h₀ t hst
  have hs' := zero_lt_one.trans_le hs
  have ht := hs'.trans_le hst
  have hr : 1 ≤ (t:ℝ)/s := (one_le_div (NNReal.coe_pos.mpr hs')).mpr hst
  obtain ⟨hb₁,hb₂⟩ := hb s t hs hst
  obtain ⟨hw₁,hw₂⟩ := hw _ _ (beta_div_pos ht) (beta_div_antitone hs' hst) h₀.le
  rw [div_div_div_comm] at hw₁ hw₂
  have h := ratio hr (div_pos (beta_pos _) (beta_pos _)) hc hC he hb₂ hw₁ hw₂
  rw [spatialWidth,spatialWidth,mul_div_mul_comm]
  exact ⟨le_trans (mul_le_mul (min_le_left _ _) (rpow_le_rpow_of_exponent_le hr
    (by linarith : ε/2 ≤ ε)) (by positivity) hc.le) hb₁,
    hb₂.trans (mul_le_mul (le_max_left _ _) (rpow_le_rpow_of_exponent_le hr
      (by linarith)) (by positivity) (hC.le.trans (le_max_left _ _))),
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (by positivity)) (div_nonneg (beta_pos _).le (beta_pos _).le)) h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem Converges.scales (hl : Converges ρ κ A₀ W₀ σ ν) :
    ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧
      ∀ x y : Time, x ≤ y →
        c*(y.val/x.val)^η ≤ A₀ y / A₀ x ∧ A₀ y / A₀ x ≤ C*(y.val/x.val)^(1/2-η) ∧
        c*(y.val/x.val)^η * (A₀ y / A₀ x) ≤ W₀ y / W₀ x ∧
        W₀ y / W₀ x ≤ C*(y.val/x.val)^(1-η) := by
  obtain ⟨c,C,η,hc,hC,he,h⟩ := relative_scales
  refine ⟨c,C,η,hc,hC,he,fun x y hxy => ?_⟩
  have ha := ((hl.height_ratio y).div (hl.height_ratio x) (hl.height_pos x).ne')
  have hw := ((hl.width_ratio y).div (hl.width_ratio x) (hl.width_pos x).ne')
  have hp : ∀ᶠ j in atTop,
      c*(y.val/x.val)^η ≤ beta (stretch (κ j) y)/beta (κ j)/(beta (stretch (κ j) x)/beta (κ j)) ∧
      beta (stretch (κ j) y)/beta (κ j)/(beta (stretch (κ j) x)/beta (κ j)) ≤ C*(y.val/x.val)^(1/2-η) ∧
      c*(y.val/x.val)^η*(beta (stretch (κ j) y)/beta (κ j)/(beta (stretch (κ j) x)/beta (κ j))) ≤
        spatialWidth (stretch (κ j) y)/spatialWidth (κ j)/(spatialWidth (stretch (κ j) x)/spatialWidth (κ j)) ∧
      spatialWidth (stretch (κ j) y)/spatialWidth (κ j)/(spatialWidth (stretch (κ j) x)/spatialWidth (κ j))
        ≤ C*(y.val/x.val)^(1-η) := by
    filter_upwards [hl.positive,(hl.stretch_large x).eventually h] with j hn hj
    have h₀ := hj _ (stretch_le (κ j) hxy)
    rw [stretch_val,stretch_val,mul_div_mul_left _ _ (Nat.cast_pos.mpr hn).ne'] at h₀
    rwa [div_div_div_cancel_right₀ (beta_pos (κ j)).ne',
      div_div_div_cancel_right₀ (spatialWidth_pos (Nat.cast_pos.mpr hn)).ne']
  exact ⟨ge_of_tendsto ha (hp.mono fun _ h => h.1),
    le_of_tendsto ha (hp.mono fun _ h => h.2.1),
    le_of_tendsto_of_tendsto (ha.const_mul _) hw (hp.mono fun _ h => h.2.2.1),
    le_of_tendsto hw (hp.mono fun _ h => h.2.2.2)⟩

theorem CostLimit.uniform (hd : CostLimit κ f) (hk : Tendsto κ atTop atTop) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun j z => κ j * loss (angularWidth (κ j)*z) / beta (κ j)) f atTop K := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  apply (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hd K hK).congr
  filter_upwards [hk.eventually (cost_equal R)] with j hj z hz
  exact hj _ (by simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hR hz)

end
end KPZ.Profiles
