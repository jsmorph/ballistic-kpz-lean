module

public import KPZ.Drift.Basic
public import KPZ.Profiles.Width
public import KPZ.Profiles.Increment

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open Fields Calibration

theorem excursion_tail (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ (τ : Time) (u : ℝ), 1 ≤ u →
      Except (σ : Measure Line) (C*exp (-u))
        (fun f => maximum (W₀ τ) f ≤ C*u^p*A₀ τ) := by
  obtain ⟨C,p,hC,hp,h⟩ := profile_tail hρ angular_contraction Centered.tail beta_growth
    superlinear_loss (by norm_num : (1:ℝ) ≤ 4) (le_refl (0:ℝ))
  refine ⟨2*C,p,by positivity,hp,fun τ u hu => ?_⟩
  have ha := hl.height_pos τ
  have hw := hl.width_pos τ
  have hu' := zero_lt_one.trans_le hu
  let S := {f : Line | 2*C*u^p*A₀ τ < maximum (W₀ τ) f}
  have ho : IsOpen S := isOpen_lt continuous_const (continuous_maximum _)
  rw [Comparison.Endpoint.Except]
  simp only [not_le]
  change (σ : Measure Line).real S ≤ _
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mp
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl.profile ho).trans
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [hl.positive,(hl.stretch_large τ).eventually_ge_atTop 1,
    (hl.stretch_width_large τ).eventually_ge_atTop 1,
    (hl.height_ratio τ).eventually_lt_const (show A₀ τ < 2*A₀ τ by linarith),
    (hl.width_ratio τ).eventually_const_lt (show W₀ τ/2 < W₀ τ by linarith)]
    with j hn hs hs' ha' hw'
  have hw'' := (lt_div_iff₀ (spatialWidth_pos (Nat.cast_pos.mpr hn))).mp hw'
  have he := h _ hs u hu
  rw [rpow_zero,mul_one] at he
  rw [lineLaw_eq,Measure.map_apply (measurable_scaled _) ho.measurableSet]
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
  apply le_trans _ (he.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w hw₁
  change 2*C*u^p*A₀ τ < maximum (W₀ τ) (scaled (κ j) w) at hw₁
  have h' := hw₁.trans_le (max_le_excursion (D := 4) (s := stretch (κ j) τ) hn hw.le
    (by linarith) w)
  have hh := mul_le_mul_of_nonneg_left ha'.le (show 0 ≤ C*u^p by positivity)
  change C*_*_ < _
  rw [← div_eq_inv_mul,lt_div_iff₀ (beta_pos _)] at h'
  rw [← mul_div_assoc,div_le_iff₀ (beta_pos _)] at hh
  linarith only [hh,h']

theorem wide_tail (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ (τ : Time) (z r u : ℝ), 1 ≤ r → 1 ≤ u →
      Except (σ : Measure Line) (C*exp (-u))
        (fun f => ∀ x : ℝ, |x-z| ≤ r*W₀ τ → |f x - f z| ≤ C*u^p*r*A₀ τ) := by
  obtain ⟨C,p,hC,hp,h⟩ := excursion_tail hρ hl
  refine ⟨C,p,hC,hp,fun τ z r u hr hu => ?_⟩
  have hw := hl.width_pos τ
  have ha := hl.height_pos τ
  have hr' := zero_lt_one.trans_le hr
  have hu' := zero_lt_one.trans_le hu
  obtain ⟨τ',he⟩ := hl.width_surj (mul_pos hr' hw)
  have ha' : A₀ τ' ≤ r*A₀ τ := by
    rcases le_total τ τ' with ht|ht
    · have ht' := hl.compare _ _ ht
      rwa [he,mul_div_cancel_right₀ _ hw.ne',div_le_iff₀ ha] at ht'
    exact (hl.height_mono ht).trans (le_mul_of_one_le_left ha.le hr)
  apply ((h τ' u hu).pull (increments hρ hl z)).imp
  intro f hf x hx
  have hv := le_maximum (recenter z f) (hx.trans_eq he.symm)
  simp only [recenter,ContinuousMap.coe_mk,sub_add_cancel] at hv
  rw [mul_assoc (C*u^p)]
  exact (hv.trans hf).trans (mul_le_mul_of_nonneg_left ha' (by positivity))

end
end KPZ.Drift
