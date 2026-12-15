module

public import KPZ.Response.BandPanel
public import KPZ.Comparison.Motion.Gap
public import KPZ.Fields.LogCost

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

/-- The ratio of consecutive time scales in the encounter estimate. -/
structure Ratio where
  K : ℕ
  A : ℝ
  ε : ℝ
  step : Step (1/2) A (K+1) ε
  large : 64*A ≤ K
  expand : ∀ r : ℝ≥0, 1 ≤ r → 32 * spatialWidth r ≤ spatialWidth (K*r)
  shrink : ∀ᶠ r : ℝ≥0 in atTop, 64*A*spatialWidth (K*r) ≤ K*spatialWidth r

theorem ratio_exists : Nonempty Ratio := by
  obtain ⟨A,hA,h⟩ := separate Range.estimates.loss Band.cone_half
  obtain ⟨c,η,hc,hη,hg⟩ := beta_growth
  obtain ⟨s,hs,hs',hd⟩ := angular_contraction.geometric
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have ht' := ((tendsto_rpow_atTop hη).comp ht).const_mul_atTop hc
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hs').const_mul (128*A)
  rw [mul_zero] at he
  obtain ⟨k,hk,hk',hk''⟩ := ((ht.eventually_ge_atTop (64*A)).and
    ((ht'.eventually_ge_atTop 32).and (he.eventually (gt_mem_nhds zero_lt_one)))).exists
  let K : ℕ := 2^k
  have hK : 64*A ≤ K := by simpa [K] using hk
  have hK' : 2 ≤ (K:ℝ)+1 := by linarith
  let ε : ℝ := 1/(16*((K:ℝ)+1))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1/4 := by unfold ε; rw [div_le_iff₀ (by positivity)]; linarith
  have hf : 2*ε*((K:ℝ)+1) ≤ 1/8 := by unfold ε; field_simp; norm_num
  refine ⟨K,A,ε,⟨Band.cone_half,hA,hK',h,hε,hε',hf⟩,hK,?_,?_⟩
  · intro r hr
    have hr' := zero_lt_one.trans_le hr
    have h₀ : r ≤ K*r := by simpa [K,dyadic] using le_dyadic r k
    have h₁ := hg r (K*r) hr h₀
    rw [NNReal.coe_mul,mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr hr').ne'] at h₁
    have h₂ : 32 ≤ c*((K:ℝ)^η) := by simpa [K] using hk'
    have h₃ := (le_div_iff₀ (beta_pos _)).mp (h₂.trans h₁)
    have h₄ := (div_le_div_iff₀ (spatialWidth_pos (hr'.trans_le h₀))
      (beta_pos _)).mp (spatialWidth_ratio hr' h₀).2
    apply le_of_mul_le_mul_right _ (beta_pos r)
    linarith only [h₄,mul_le_mul_of_nonneg_right h₃ (spatialWidth_pos hr').le]
  filter_upwards [hd,eventually_gt_atTop 0] with r h₀ hr
  have h₁ := mul_le_mul_of_nonneg_left (h₀ k).1 (by linarith : 0 ≤ A)
  have h₂ : 64*A*angularWidth (K*r) ≤ angularWidth r := by
    rw [show (K:ℝ≥0)*r = dyadic r k by simp [K,dyadic]]
    linarith only [h₁,mul_le_mul_of_nonneg_right hk''.le (angularWidth_pos hr).le]
  rw [spatialWidth,spatialWidth,NNReal.coe_mul,NNReal.coe_natCast]
  linarith only [mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ (K:ℝ)*r)]

namespace Ratio

variable (g : Ratio) {r : ℝ≥0} {X z a d : ℝ}

theorem size : 128 ≤ (g.K:ℝ) := by
  linarith only [g.large,g.step.factor]

theorem one : 1 ≤ (g.K:ℝ≥0) := by
  have h : 1 ≤ (g.K:ℝ) := by linarith [g.size]
  exact_mod_cast h

theorem le (r : ℝ≥0) : r ≤ g.K*r :=
  le_mul_of_one_le_left r.coe_nonneg g.one

theorem upper (hr : 0 < r) :
    beta (g.K*r) ≤ g.K*beta r ∧ spatialWidth (g.K*r) ≤ g.K*spatialWidth r := by
  have hp := NNReal.coe_pos.mpr hr
  have hq := NNReal.coe_pos.mpr (hr.trans_le (g.le r))
  have hb := (div_le_div_iff₀ hq (beta_pos _)).mp (beta_ratio hr (g.le r))
  have hw := (div_le_div_iff₀ hq (spatialWidth_pos (hr.trans_le (g.le r)))).mp
    (spatialWidth_ratio hr (g.le r)).1
  rw [NNReal.coe_mul,NNReal.coe_natCast] at hb hw
  constructor <;> apply le_of_mul_le_mul_right _ hp <;> linarith only [hb,hw]

theorem slow (hr : 0 < r)
    (hs : 64*g.A*spatialWidth (g.K*r) ≤ g.K*spatialWidth r)
    (ha : 0 < a) (hd : d = (g.K+1)*a) (hz : |z/a| ≤ g.A*|X/d|) :
    64 * (|z|/spatialWidth r) ≤ |z|/spatialWidth r + |X-z|/spatialWidth (g.K*r) := by
  have hA : 0 < g.A := by linarith only [g.step.factor]
  have hK : 0 < (g.K:ℝ) := by linarith [g.size]
  have hd' : 0 < d := hd.symm ▸ (by positivity : 0 < ((g.K:ℝ)+1)*a)
  rw [abs_div,abs_div,abs_of_pos ha,abs_of_pos hd',← mul_div_assoc,
    div_le_div_iff₀ ha hd',hd,← mul_assoc] at hz
  have h₁ := le_of_mul_le_mul_right hz ha
  have h₂ := mul_le_mul_of_nonneg_left (show |X| ≤ |z| + |X-z| by
    simpa using abs_add_le z (X-z)) hA.le
  have h₃ : (g.K:ℝ) * |z| ≤ g.A * (|z| + |X-z|) := by
    linarith only [h₁,h₂,abs_nonneg z]
  have hw := spatialWidth_pos hr
  have hw' := spatialWidth_pos (hr.trans_le (g.le r))
  have h₄ : 64 * (|z|/spatialWidth r) ≤
      64*g.A / g.K * (|z|/spatialWidth r) + 64*g.A / g.K * (|X-z|/spatialWidth r) := by
    field_simp
    linarith only [h₃]
  refine h₄.trans (add_le_add (mul_le_of_le_one_left (by positivity)
    ((div_le_one hK).mpr g.large)) ?_)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg (X-z))]

end Ratio

end Annulus

end Coordinates

end Response

end
end KPZ
