module

public import KPZ.Profiles.Sublinear
public import KPZ.Mixing.Coding
public import KPZ.Response.Transfer
public import KPZ.Response.FlatOscillation

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Equilibrium Response

variable {ρ : ProbabilityMeasure Profile} {t : ℝ≥0} {ζ : ℝ} {n : ℕ}

theorem stationary_window (hρ : StationarySlopes ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ R : ℕ, (R:ℝ) ≤ spatialWidth t →
      NormBound (stationaryLaw ρ) (windowSup walk R) 4 (B*beta t) := by
  obtain ⟨B,hB,h⟩ := window_moments hρ angular_contraction Centered.tail beta_growth
    superlinear_loss le_rfl (by norm_num : (1:ℝ≥0∞) ≤ 4) (by norm_num)
  refine ⟨B,hB,fun t ht R hR => ?_⟩
  have hm := measurable_windowSup measurable_walk R
  have h₀ := h t ht
  rw [one_mul] at h₀
  have hx : NormBound (ρ : Measure Profile) (windowSup walk R ∘ realSlopes) 4 (B*beta t) := by
    apply h₀.mono_ae (hm.comp measurable_realSlopes).aestronglyMeasurable
    filter_upwards with w
    rw [Function.comp_apply, abs_of_nonneg (windowSup_nonneg _ _ _)]
    apply windowSup_le
    intro i hi
    rw [walk_realSlopes]
    exact (pin_le_excursion (mem_window.mpr ((mem_window.mp hi).trans (Nat.le_floor hR)))
      w).trans (le_abs_self _)
  unfold stationaryLaw
  constructor
  · rw [memLp_map_measure_iff hm.aestronglyMeasurable measurable_realSlopes.aemeasurable]
    exact hx.finite
  · rw [← toReal_eLpNorm,eLpNorm_map_measure hm.aestronglyMeasurable
      measurable_realSlopes.aemeasurable,toReal_eLpNorm]
    exact hx.bound

theorem large_window (hρ : StationarySlopes ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, 1 ≤ u →
      ∀ R : ℕ, 0 < R → (R:ℝ) ≤ u * spatialWidth n →
        NormBound (stationaryLaw ρ) (windowSup walk R) 4 (B*beta n*u) := by
  obtain ⟨B,hB,h⟩ := stationary_window hρ
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop 1,(spatialWidth_tendsto beta_growth).comp
    (tendsto_natCast_atTop_atTop (R := ℝ≥0)) |>.eventually_ge_atTop 1] with n hn hw u hu R _ hR
  have hn' : 1 ≤ (n:ℝ≥0) := by exact_mod_cast hn
  obtain ⟨s,hs,he⟩ := enlarge hu (t := n) hw
  apply (h s (hn'.trans hs) R (hR.trans_eq he.symm)).mono
  have hr := (spatialWidth_ratio (zero_lt_one.trans_le hn') hs).2
  rw [div_le_div_iff₀ (spatialWidth_pos (zero_lt_one.trans_le (hn'.trans hs)))
    (beta_pos s), he] at hr
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply le_of_mul_le_mul_left _ (width_pos_nat hn)
  linarith only [hr]

theorem relative_width : RelativeWidthGrowth := by
  obtain ⟨C,η,hC,hη,h⟩ := Mixing.rate
  obtain ⟨c,p,hc,hp,hb⟩ := beta_growth
  refine ⟨c^η/C,p*η,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr s hrs
  have hr₀ := zero_lt_one.trans_le hr
  have hs₀ := hr₀.trans_le hrs
  have hr' := NNReal.coe_pos.mpr hr₀
  have hs' := NNReal.coe_pos.mpr hs₀
  have hw := spatialWidth_pos hr₀
  have hw' := spatialWidth_pos hs₀
  have hbr := beta_pos r
  have hbs := beta_pos s
  have h₁ : spatialWidth r / spatialWidth s * (c * ((s:ℝ)/r)^p) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left (hb r s hr hrs) (by positivity))
    exact (mul_le_mul_of_nonneg_right (spatialWidth_ratio hr₀ hrs).2 (by positivity)).trans_eq
      (by field_simp)
  have h₂ : beta s / beta r * (spatialWidth r / spatialWidth s) *
      (c * ((s:ℝ)/r)^p)^η ≤ C := by
    apply le_trans (mul_le_mul_of_nonneg_right (h r s hr hrs) (by positivity))
    rw [mul_assoc,← mul_rpow (by positivity) (by positivity)]
    exact mul_le_of_le_one_right hC.le (rpow_le_one (by positivity) h₁ hη.le)
  calc
    _ = (beta s / beta r * (spatialWidth r / spatialWidth s) *
        (c * ((s:ℝ)/r)^p)^η) / C * (beta r / spatialWidth r) := by
      rw [mul_rpow hc.le (by positivity),← rpow_mul (by positivity)]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hC).mpr h₂)

theorem transfer (hρ : StationarySlopes ρ) (hζ : 0 < ζ) : FlatTransfer ρ ζ :=
  (Mixing.intrinsic_coding hρ).transfer_of_window hρ relative_width
    (flat_oscillation angular_contraction Centered.tail beta_growth superlinear_loss)
    hζ (large_window hρ)

end
end KPZ.Brownian
