module

public import KPZ.Fields.Modulus
public import KPZ.Fields.Scales

@[expose] public section

namespace KPZ.EndpointMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Calibration Fields Real
noncomputable section

variable {α a : ℝ} {t : ℝ≥0} {x : ℤ} {n : ℕ}

def envelope (α : ℝ) (t : ℝ≥0) :=
  sSup ((fun r : ℝ≥0 => ((t:ℝ) / r)^α * beta r) '' Set.Icc 1 t)

def radius (α : ℝ) (t : ℝ≥0) := (t:ℝ) * width (envelope α t / t)

theorem envelope_max (α : ℝ) (ht : 1 ≤ t) :
    IsGreatest ((fun r : ℝ≥0 => ((t:ℝ) / r)^α * beta r) '' Set.Icc 1 t) (envelope α t) := by
  have hf : ContinuousOn (fun r : ℝ≥0 => ((t:ℝ) / r)^α * beta r) (Set.Icc 1 t) := by
    intro r hr
    have hp := zero_lt_one.trans_le hr.1
    have hp' := NNReal.coe_pos.mpr hp
    have ht' := NNReal.coe_pos.mpr (hp.trans_le hr.2)
    exact (((continuousAt_const.div NNReal.continuous_coe.continuousAt hp'.ne').rpow_const
      (Or.inl (div_pos ht' hp').ne')).mul (beta_continuous hp)).continuousWithinAt
  exact (isCompact_Icc.image_of_continuousOn hf).isGreatest_sSup
    ((Set.nonempty_Icc.mpr ht).image _)

theorem beta_le_envelope (α : ℝ) (ht : 1 ≤ t) : beta t ≤ envelope α t := by
  have ht' := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  simpa [div_self ht'.ne'] using (envelope_max α ht).2 ⟨t,⟨ht,le_rfl⟩,rfl⟩

theorem power_le_envelope (hα : 45/100 ≤ α) (ht : 1 ≤ t) :
    (t:ℝ)^(45/100:ℝ) ≤ envelope α t := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  apply (rpow_le_rpow_of_exponent_le ht' hα).trans
  apply (le_mul_of_one_le_right (rpow_nonneg t.coe_nonneg α) (beta_one_le 1)).trans
  simpa using (envelope_max α ht).2 ⟨1,⟨le_rfl,ht⟩,rfl⟩

theorem envelope_upper (hα : α ≤ 1/2) (ht : 1 ≤ t) :
    envelope α t ≤ speed * √(t:ℝ) := by
  obtain ⟨r,⟨hr,hr'⟩,he⟩ := (envelope_max α ht).1
  have hr₀ := NNReal.coe_pos.mpr (zero_lt_one.trans_le hr)
  have htr := (one_le_div hr₀).mpr (NNReal.coe_le_coe.mpr hr')
  rw [← he]
  refine (mul_le_mul (rpow_le_rpow_of_exponent_le htr hα) (beta_upper hr)
    (beta_pos _).le (by positivity)).trans_eq ?_
  rw [← sqrt_eq_rpow,sqrt_div t.coe_nonneg]
  have := Real.sqrt_pos_of_pos hr₀
  field_simp

structure Window (t : ℝ≥0) (x : ℤ) (a : ℝ) : Prop where
  beta : KPZ.beta t ≤ a
  power : (t:ℝ)^(45/100:ℝ) ≤ a
  upper : a ≤ speed * √(t:ℝ)
  distance : |(x:ℝ)| ≤ (t:ℝ)/2
  shape : shapeCost t 0 x ≤ a

theorem Window.pos (h : Window t x a) : 0 < a := (beta_pos _).trans_le h.beta

theorem Window.one (h : Window t x a) : 1 ≤ a := (beta_one_le _).trans h.beta

theorem radius_lower (α : ℝ) (ht : 1 ≤ t) : spatialWidth t ≤ radius α t := by
  have hp := zero_lt_one.trans_le ht
  have h := div_le_div_of_nonneg_right (beta_le_envelope α ht) t.coe_nonneg
  exact mul_le_mul_of_nonneg_left
    (width_mono (beta_div_pos hp).le ((beta_div_pos hp).le.trans h) h) t.coe_nonneg

theorem endpoint_window :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ α : ℝ, 45/100 ≤ α → α ≤ 1/2 → ∀ x : ℤ,
      |(x:ℝ)| ≤ radius α t / 4 + 8 → Window t x (envelope α t) := by
  filter_upwards [eventually_ge_atTop 1,(spatialWidth_tendsto beta_growth).eventually_ge_atTop 32]
    with t ht hW α hα hα' x hx
  have hp := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  have he := beta_le_envelope α ht
  have ha := div_pos ((beta_pos _).trans_le he) hp
  have hw := width_mem ha.le
  have hr : radius α t ≤ t := mul_le_of_le_one_right hp.le hw.2
  have hr' := hW.trans (radius_lower α ht)
  have hf : |(x:ℝ)| ≤ radius α t := by linarith
  refine ⟨he,power_le_envelope hα ht,envelope_upper hα' ht,by linarith,?_⟩
  have hy : |(x:ℝ)/t| ≤ width (envelope α t / t) := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀' hp]
    exact hf
  rw [shapeCost,Int.cast_zero,sub_zero,← loss_abs,← le_div_iff₀' hp]
  exact (loss_mono ⟨abs_nonneg _,hy.trans hw.2⟩ hw hy).trans (loss_width_le ha.le)

end

end KPZ.EndpointMoments
