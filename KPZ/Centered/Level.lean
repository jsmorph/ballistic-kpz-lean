module

public import KPZ.Centered.Resampling
public import KPZ.Centered.Window

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

variable {t s : ℝ≥0} {x : ℤ} {C p A q u a : ℝ}

def level (t : ℝ≥0) (x : ℤ) := (B t x + beta t)/beta t

theorem level_one (t : ℝ≥0) (x : ℤ) : 1 ≤ level t x :=
  (one_le_div (beta_pos t)).mpr (le_add_of_nonneg_left (B_nonneg t x))

theorem level_mul (t : ℝ≥0) (x : ℤ) : level t x * beta t = B t x + beta t :=
  div_mul_cancel₀ _ (beta_pos t).ne'

theorem mass_upper (ht : 1 ≤ t) (x : ℤ) :
    B t x+beta t ≤ (speed+beta 1)*t := by
  rw [add_mul]
  refine add_le_add (B_upper _ _) ?_
  have hb := beta_div_antitone zero_lt_one ht
  rw [NNReal.coe_one,div_one,div_le_iff₀ (NNReal.coe_pos.mpr (zero_lt_one.trans_le ht))] at hb
  exact hb

theorem level_upper (hg : BetaGrowth) : ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, level t x ≤ t := by
  obtain ⟨c,η,hc,hη,hh⟩ := hg
  have he := (tendsto_rpow_atTop hη).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [he.eventually_ge_atTop ((speed+beta 1)/c),eventually_ge_atTop 1] with t hu ht x
  have h := hh 1 t le_rfl ht
  rw [NNReal.coe_one,div_one,le_div_iff₀ (beta_pos 1)] at h
  have h' : speed+beta 1 ≤ c*(t:ℝ)^η := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hu
  rw [level,div_le_iff₀ (beta_pos t),mul_comm (t:ℝ)]
  exact (mass_upper ht x).trans (mul_le_mul_of_nonneg_right
    (h'.trans ((le_mul_of_one_le_right (by positivity) (beta_one_le 1)).trans h)) t.coe_nonneg)

def Relative (t : ℝ≥0) (x : ℤ) (u A p W : ℝ) : Prop :=
  (clocks t).real {ω | A*u^p*W < |Q0 t 0 x ω-B t x|} ≤ 10*exp (-u)

theorem relative_of_absolute {W : ℝ} (hW : beta t ≤ W) (hu : 1 ≤ u) (hq : 1 ≤ q) (hC : 1 ≤ C)
    (h : (clocks t).real {ω | C*u^q*(B t x+beta t) < |Q0 t 0 x ω|} ≤ 5*exp (-u))
    (hA : (C+1)*u^q*level t x ≤ A*u^p) : Relative t x u A p W := by
  have hb := B_nonneg t x
  have hc := beta_pos t
  have he := one_le_rpow hu (zero_le_one.trans hq)
  have hr : C*u^q*(B t x+beta t) + B t x ≤ A*u^p*W := by
    calc
      _ ≤ (C+1)*u^q*(B t x+beta t) := by
        linarith only [le_mul_of_one_le_left (add_nonneg hb hc.le) he,hc]
      _ = (C+1)*u^q*level t x*beta t := by rw [mul_assoc _ (level t x),level_mul]
      _ ≤ _ := mul_le_mul hA hW hc.le
        ((mul_nonneg (mul_nonneg (by linarith) (zero_le_one.trans he))
          (zero_le_one.trans (level_one _ _))).trans hA)
  refine le_trans ?_ (h.trans (by linarith only [exp_pos (-u)]))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  have h₁ := abs_sub (Q0 t 0 x ω) (B t x)
  rw [abs_of_nonneg hb] at h₁
  exact lt_of_not_ge fun hn => not_lt_of_ge
    (h₁.trans ((add_le_add hn le_rfl).trans hr)) hω

theorem exponential_beats (ha : 0 < a) (C r : ℝ) :
    ∀ᶠ L : ℝ in atTop, C*L^r*exp (-(L^a)) ≤ 1 := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r/a) 1 (by norm_num)).comp
    (tendsto_rpow_atTop ha)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with L hr hL
  change C*((L^a)^(r/a)*exp (-1*L^a)) < 1 at hr
  rw [neg_one_mul,← rpow_mul hL.le,mul_div_cancel₀ _ ha.ne',← mul_assoc] at hr
  exact hr.le

end
end KPZ.Centered
