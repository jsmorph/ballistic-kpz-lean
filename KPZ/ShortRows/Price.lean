module

public import KPZ.ShortRows.Prepared
public import KPZ.Response.AnnulusUpper
public import KPZ.Response.AnnulusLower

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Comparison.Endpoint Comparison.Shape Comparison.Motion
open Response Response.Coordinates Response.Coordinates.Band Response.Coordinates.Annulus

variable {p B C E m R D Y : ℝ} {s r t : ℝ≥0} {i j : ℤ}

def price (s : ℝ≥0) := beta s / (2*spatialWidth s)

theorem price_pos (hs : 0 < s) : 0 < price s :=
  div_pos (beta_pos _) (mul_pos (by norm_num) (spatialWidth_pos hs))

theorem price_width (hs : 0 < s) : price s*spatialWidth s = beta s/2 := by
  unfold price
  have hw := spatialWidth_pos hs
  field_simp

theorem linear_price : ∀ᶠ s : ℝ≥0 in atTop, ∀ h : ℝ, 0 < h → ∀ m : ℝ, 1 ≤ m → h ≤ m*s →
    ∀ z : ℝ, price s*|z| ≤ bill (1/2) h z / 2 + m*beta s := by
  filter_upwards [eventually_gt_atTop 0,beta_div_tendsto.eventually_lt_const quarter_loss]
    with s hs hb h hh m hm hm' z
  have h₁ := angularWidth_pos hs
  have h₂ := NNReal.coe_pos.mpr hs
  have h₃ : angularWidth s ≤ 1/2 := by
    by_contra! hn
    have ha := loss_mono (a := 1/4) (b := angularWidth s) (by norm_num)
      ⟨h₁.le,angularWidth_le_one hs⟩ (by linarith)
    exact hb.not_ge (ha.trans (width_max (beta_div_pos hs).le).1.2)
  have h₄ : (s:ℝ)*loss (angularWidth s) = beta s :=
    angularWidth_loss hs (hb.le.trans (loss_mono (by norm_num) (by norm_num) (by norm_num)))
  have h₅ : 0 ≤ m*beta s := mul_nonneg (zero_le_one.trans hm) (beta_pos _).le
  rcases le_total (angularWidth s*h) |z| with hu | hu
  · have hi := cone_half.bill_lower hh h₁ h₃ hu
    have he : loss (angularWidth s)/angularWidth s = 2*price s := by
      unfold price spatialWidth
      rw [← h₄]
      field_simp
    rw [he] at hi
    linarith only [hi,h₅]
  · have hi := hu.trans (mul_le_mul_of_nonneg_left hm' h₁.le)
    have hv : |z| ≤ m*spatialWidth s := by unfold spatialWidth; linarith only [hi]
    have hg := mul_le_mul_of_nonneg_left hv (price_pos hs).le
    linarith only [hg,congrArg (m * ·) (price_width hs),
      cone_half.bill_nonneg hh.le z,h₅]

theorem local_bill (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ (i j : ℤ) (h : ℝ), (s:ℝ)/4 ≤ h →
      |(j:ℝ)-i| ≤ B*spatialWidth s →
      |(j:ℝ)-i| ≤ (1/2)*h ∧ bill (1/2) h ((j:ℝ)-i) ≤ C*beta s := by
  obtain ⟨C,P,δ,hC,_,hδ,h⟩ := poly_shape Range.estimates.window angular_contraction
    (show 1 ≤ 4*B by linarith) (by norm_num : (0:ℝ) ≤ 0)
  refine ⟨C,hC,?_⟩
  have ht : Tendsto (fun s : ℝ≥0 => s/4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually h,ht.eventually_ge_atTop 1] with s hh hs i j u hu hd
  let t := s/4
  have h₁ : (t:ℝ) = (s:ℝ)/4 := by simp [t]
  have h₂ : 0 < t := zero_lt_one.trans_le hs
  have h₃ := NNReal.coe_pos.mpr h₂
  have h₄ : t ≤ s := NNReal.coe_le_coe.mp (by linarith)
  have hw := (spatialWidth_ratio h₂ h₄).1
  rw [div_le_div_iff₀ (NNReal.coe_pos.mpr (h₂.trans_le h₄)) (spatialWidth_pos (h₂.trans_le h₄))]
    at hw
  have hw' : spatialWidth s ≤ 4*spatialWidth t := by
    apply le_of_mul_le_mul_left _ h₃
    linarith only [hw,congrArg (· * spatialWidth t) h₁]
  specialize hh 1 le_rfl (one_le_rpow (by exact_mod_cast hs) hδ.le)
  simp only [one_rpow,mul_one] at hh
  have hh' : |(j:ℝ)-i| ≤ 4*B*spatialWidth t :=
    hd.trans (by linarith only [mul_le_mul_of_nonneg_left hw' (zero_le_one.trans hB)])
  have h₆ : |(j:ℝ)-i| ≤ 1/2*t := by linarith only [hh.1,hh',h₃]
  refine ⟨by linarith only [h₆,h₁,hu],
    (cone_half.bill_decreasing h₃ (h₁.le.trans hu) _).trans ?_⟩
  rw [bill_inside (by rwa [abs_div,abs_of_pos h₃,div_le_iff₀ h₃])]
  have hv := hh.2 0 (j-i) (by simpa using (abs_nonneg _).trans hh') (by simpa using hh')
  exact le_trans (by simpa [shapeCost,t] using hv)
    (mul_le_mul_of_nonneg_left (beta_mono h₂ h₄) hC.le)

end
end KPZ.ShortRows
