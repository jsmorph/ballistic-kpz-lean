module

public import KPZ.Gain.Resampling
public import KPZ.Superlinear.Angular
public import KPZ.HeightMoments.Theorem

@[expose] public section

namespace KPZ.Fields

open MeasureTheory ProbabilityTheory Filter Real Calibration Intervals HeightMoments
open scoped NNReal

theorem beta_upper_growth : Response.BetaUpperGrowth := Gain.upper Gain.resampling_bound

/-- Theorem 18.1.  The moment estimates apply to every measurable score
between the fixed and free endpoint scores. -/
theorem intrinsic_scales :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
      (∀ s t : ℝ≥0, 1 ≤ s → s ≤ t →
        c*((t:ℝ)/s)^ε ≤ beta t / beta s ∧ beta t / beta s ≤ C*((t:ℝ)/s)^(1/2-ε)) ∧
      (∀ p q : ℝ, 0 < p → p ≤ q → q ≤ loss 1 →
        c*(p/q)^(1-ε) ≤ width p / width q ∧ width p / width q ≤ C*(p/q)^ε) ∧
      (∀ t : ℝ≥0, 1 ≤ t → ∀ X, ScoreRange X →
        (speed*t-(∫ ω, X ω ∂clocks t)) ∈ Set.Icc (c*beta t) (C*beta t) ∧
        variance X (clocks t) ∈ Set.Icc (c*beta t^2) (C*beta t^2) ∧
        Integrable (HeightMoments.weight c t X) process ∧ (∫ ξ, HeightMoments.weight c t X ξ ∂process) ≤ C) ∧
      ∀ t : ℝ≥0, IdentDistrib (fun ω => (height 0 ω : ℝ)) HeightMoments.free (clocks t) (clocks t) := by
  obtain ⟨a,e,ha,he,h₁⟩ := beta_growth
  obtain ⟨A,f,hA,hf,h₂⟩ := beta_upper_growth
  obtain ⟨g,b,B,hg,hb,hB,h₃⟩ := angular_powers
  obtain ⟨d,D,z,hd,hD,hz,h₄⟩ := moments beta_upper_growth
  let ε := min (min e f) g
  let c := min (min a b) (min d z)
  let C := max (max A B) D
  have he' : ε ≤ e := (min_le_left _ _).trans (min_le_left _ _)
  have hf' : ε ≤ f := (min_le_left _ _).trans (min_le_right _ _)
  have hg' : ε ≤ g := min_le_right _ _
  have ha' : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hb' : c ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hd' : c ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hz' : c ≤ z := (min_le_right _ _).trans (min_le_right _ _)
  have hA' : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hB' : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hD' : D ≤ C := le_max_right _ _
  refine ⟨ε,c,C,lt_min (lt_min he hf) hg,lt_min (lt_min ha hb) (lt_min hd hz),
    hD.trans_le hD',?_,?_,?_,HeightMoments.flat_law⟩
  · intro s t hs hst
    have h : 1 ≤ (t:ℝ)/s := (one_le_div (NNReal.coe_pos.mpr
      (zero_lt_one.trans_le hs))).mpr hst
    exact ⟨le_trans (mul_le_mul ha' (rpow_le_rpow_of_exponent_le h he')
      (by positivity) ha.le) (h₁ s t hs hst),
      (h₂ s t hs hst).trans (mul_le_mul hA' (rpow_le_rpow_of_exponent_le h
        (sub_le_sub_left hf' _)) (by positivity) (hD.le.trans hD'))⟩
  · intro p q hp hpq hq
    have hu := hp.trans_le hpq
    have h := (div_le_one hu).mpr hpq
    obtain ⟨hl,hr⟩ := h₃ p q hp hpq hq
    exact ⟨le_trans (mul_le_mul hb' (rpow_le_rpow_of_exponent_ge (div_pos hp hu) h
      (sub_le_sub_left hg' _)) (by positivity) hb.le) hl,
      hr.trans (mul_le_mul hB' (rpow_le_rpow_of_exponent_ge (div_pos hp hu) h hg')
        (by positivity) (hD.le.trans hD'))⟩
  intro t ht X hX
  obtain ⟨⟨hl,hr⟩,⟨hv,hw⟩,hi,hw'⟩ := h₄ t ht X hX
  have hp := beta_pos t
  have hm (ξ) : HeightMoments.weight c t X ξ ≤ HeightMoments.weight z t X ξ := by
    unfold HeightMoments.weight
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz' hp.le)
      (add_nonneg (abs_nonneg _) (Z_nonneg t ξ)))
  have hi' := hi.mono_nonneg (hX.weight c t).aestronglyMeasurable
    (ae_of_all _ fun _ => (exp_pos _).le) (ae_of_all _ hm)
  exact ⟨⟨(mul_le_mul_of_nonneg_right hd' hp.le).trans hl,
    hr.trans (mul_le_mul_of_nonneg_right hD' hp.le)⟩,
    ⟨(mul_le_mul_of_nonneg_right hd' (sq_nonneg _)).trans hv,
      hw.trans (mul_le_mul_of_nonneg_right hD' (sq_nonneg _))⟩,
    hi',(integral_mono hi' hi hm).trans (hw'.trans hD')⟩

end KPZ.Fields
