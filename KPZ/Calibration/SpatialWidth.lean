module

public import KPZ.Calibration.Width
public import KPZ.Quadratic

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

def angularWidth (t : ℝ≥0) := width (beta t / (t : ℝ))

def spatialWidth (t : ℝ≥0) := t * angularWidth t

theorem width_continuous {b : ℝ} (hb : 0 < b) : ContinuousAt width b := by
  have h := width_concave.continuousOn_interior
  rw [interior_Ici] at h
  exact h.continuousAt (isOpen_Ioi.mem_nhds hb)

theorem tilt_continuous {s : ℝ≥0} (hs : 0 < s) : ContinuousAt tilt s := by
  have hr : ContinuousAt (fun t : ℝ≥0 => 1 / (t : ℝ)) s := by fun_prop (disch := positivity)
  have ht : ∀ᶠ t in 𝓝 s, 0 < t := lt_mem_nhds hs
  obtain ⟨hp,he⟩ := tilt_spec hs
  have hq : 0 < pressure (tilt s) := he.symm ▸ one_div_pos.mpr (NNReal.coe_pos.mpr hs)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    rcases le_or_gt x 0 with h|h
    · exact ht.mono fun t ht' => h.trans_lt (tilt_spec ht').1
    have hl := (pressure_lt h.le hx hq).trans_eq he
    filter_upwards [ht,hr.tendsto.eventually (lt_mem_nhds hl)] with t ht' h'
    rw [← (tilt_spec ht').2] at h'
    exact lt_of_not_ge fun hle => h'.not_ge (pressure_mono (tilt_spec ht').1.le h.le hle)
  · intro x hx
    have hu := hp.trans hx
    have hh := pressure_lt hp.le hx (hq.trans_le (pressure_mono hp.le hu.le hx.le))
    rw [he] at hh
    filter_upwards [ht,hr.tendsto.eventually (gt_mem_nhds hh)] with t ht' h'
    rw [← (tilt_spec ht').2] at h'
    exact lt_of_not_ge fun hle => h'.not_ge (pressure_mono hu.le (tilt_spec ht').1.le hle)

theorem beta_continuous {s : ℝ≥0} (hs : 0 < s) : ContinuousAt beta s :=
  continuousAt_const.max (continuousAt_const.div (tilt_continuous hs) (tilt_spec hs).1.ne')

theorem beta_div_pos {t : ℝ≥0} (ht : 0 < t) : 0 < beta t / (t : ℝ) :=
  div_pos (zero_lt_one.trans_le (beta_one_le t)) (NNReal.coe_pos.mpr ht)

theorem angularWidth_continuous {t : ℝ≥0} (ht : 0 < t) : ContinuousAt angularWidth t :=
  (width_continuous (beta_div_pos ht)).comp (f := fun t : ℝ≥0 => beta t / (t : ℝ))
    ((beta_continuous ht).div (by fun_prop) (NNReal.coe_pos.mpr ht).ne')

theorem spatialWidth_continuous {t : ℝ≥0} (ht : 0 < t) : ContinuousAt spatialWidth t :=
  ContinuousAt.mul (by fun_prop) (angularWidth_continuous ht)

theorem angularWidth_pos {t : ℝ≥0} (ht : 0 < t) : 0 < angularWidth t :=
  width_pos (beta_div_pos ht)

theorem angularWidth_le_one {t : ℝ≥0} (ht : 0 < t) : angularWidth t ≤ 1 :=
  (width_mem (beta_div_pos ht).le).2

theorem spatialWidth_pos {t : ℝ≥0} (ht : 0 < t) : 0 < spatialWidth t :=
  mul_pos (NNReal.coe_pos.mpr ht) (angularWidth_pos ht)

theorem spatialWidth_le (t : ℝ≥0) : spatialWidth t ≤ t :=
  mul_le_of_le_one_right t.coe_nonneg ((width_mem
    (div_nonneg (zero_le_one.trans (beta_one_le _)) t.coe_nonneg)).2)

theorem width_scales {r s a b : ℝ} (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (h : r/s ≤ a/b) :
    r/s ≤ r*width (a/r) / (s*width (b/s)) ∧ r*width (a/r) / (s*width (b/s)) ≤ a/b := by
  have hp := div_pos hb hs
  have hq := div_pos ha hr
  have hpq : b/s ≤ a/r := (div_le_div_iff₀ hs hr).mpr
    (by rw [mul_comm]; exact (div_le_div_iff₀ hs hb).mp h)
  have hm := width_mono hp.le hq.le hpq
  have hw : width (a/r) / width (b/s) ≤ (a/r) / (b/s) := by
    rw [div_le_div_iff₀ (width_pos hp) hp,mul_comm (a/r)]
    exact (div_le_div_iff₀ hq hp).mp (width_ratio hp hpq)
  rw [← div_mul_div_comm]
  refine ⟨le_mul_of_one_le_right (div_pos hr hs).le ((one_le_div (width_pos hp)).mpr hm),?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left hw (div_pos hr hs).le)
  exact le_of_eq (by field_simp)

theorem beta_ratio {r s : ℝ≥0} (hr : 0 < r) (h : r ≤ s) :
    (r : ℝ) / s ≤ beta r / beta s := by
  have hs := hr.trans_le h
  have hr' := NNReal.coe_pos.mpr hr
  have hs' := NNReal.coe_pos.mpr hs
  have hb := zero_lt_one.trans_le (beta_one_le s)
  rw [div_le_div_iff₀ hs' hb,beta,mul_max_of_nonneg _ _ hr'.le]
  refine max_le ?_ ?_
  · rw [mul_one]
    exact (NNReal.coe_le_coe.mpr h).trans (le_mul_of_one_le_left hs'.le (beta_one_le r))
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 (1/tilt r)) hs'.le)
    have h1 := (tilt_spec hr).1
    have h2 := (tilt_spec hs).1
    field_simp
    rw [mul_comm (tilt s)]
    exact tilt_ratio hr h

theorem beta_div_antitone {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) :
    beta s / (s : ℝ) ≤ beta r / (r : ℝ) := by
  have h := beta_ratio hr hrs
  have hs := NNReal.coe_pos.mpr (hr.trans_le hrs)
  rw [div_le_div_iff₀ hs (zero_lt_one.trans_le (beta_one_le _)),mul_comm (r : ℝ)] at h
  exact (div_le_div_iff₀ hs (NNReal.coe_pos.mpr hr)).mpr h

theorem angularWidth_antitone {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) :
    angularWidth s ≤ angularWidth r :=
  width_mono (beta_div_pos (hr.trans_le hrs)).le (beta_div_pos hr).le (beta_div_antitone hr hrs)

theorem spatialWidth_ratio {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) :
    (r : ℝ)/s ≤ spatialWidth r / spatialWidth s ∧
      spatialWidth r / spatialWidth s ≤ beta r / beta s :=
  width_scales (NNReal.coe_pos.mpr hr) (NNReal.coe_pos.mpr (hr.trans_le hrs))
    (zero_lt_one.trans_le (beta_one_le _)) (zero_lt_one.trans_le (beta_one_le _)) (beta_ratio hr hrs)

theorem spatialWidth_mono {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) :
    spatialWidth r ≤ spatialWidth s := by
  rw [← div_le_one (spatialWidth_pos (hr.trans_le hrs))]
  exact (spatialWidth_ratio hr hrs).2.trans
    ((div_le_one (zero_lt_one.trans_le (beta_one_le _))).mpr (beta_mono hr hrs))

theorem beta_div_tendsto :
    Tendsto (fun t : ℝ≥0 => beta t / (t : ℝ)) atTop (𝓝 0) := by
  have hl := (tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)).const_div_atTop speed
  apply squeeze_zero' _ _ hl
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (beta_div_pos ht).le
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hp := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  simp only [Function.comp_apply,id_eq]
  rw [div_le_div_iff₀ hp (sqrt_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_right (beta_upper ht) (sqrt_nonneg _)).trans_eq
    (by rw [mul_assoc,mul_self_sqrt hp.le])

theorem spatialWidth_lower {t : ℝ≥0} (ht : 1 ≤ t) :
    beta t / speed ≤ spatialWidth t := by
  have hp := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  have hb := beta_div_pos (zero_lt_one.trans_le ht)
  have h : beta t / (t : ℝ) ≤ speed := by
    rw [div_le_iff₀ hp]
    apply (beta_upper ht).trans
    apply mul_le_mul_of_nonneg_left _ speed_pos.le
    rw [sqrt_le_iff]
    exact ⟨hp.le,by nlinarith [show (1 : ℝ) ≤ t by exact_mod_cast ht]⟩
  have hr := width_ratio hb h
  rw [width_one (loss_upper (by simp)),div_le_div_iff₀ speed_pos hb,one_mul,div_le_iff₀ hp] at hr
  rw [spatialWidth,angularWidth,div_le_iff₀ speed_pos]
  linarith

theorem angularWidth_loss {t : ℝ≥0} (ht : 0 < t) (hu : beta t / (t : ℝ) ≤ loss 1) :
    t * loss (angularWidth t) = beta t := by
  rw [angularWidth,loss_width (beta_div_pos ht).le hu,mul_div_cancel₀ _ (NNReal.coe_pos.mpr ht).ne']

end
end KPZ
