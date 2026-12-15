module

public import KPZ.Intrinsic.Resolution
public import KPZ.Fields.Moments

@[expose] public section

namespace KPZ.Intrinsic

open MeasureTheory Filter Set Topology Interpolation Intervals Fields Calibration
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal
noncomputable section

variable {W A : ℕ → ℝ} {p α C : ℝ} {K : Set R4up} {n : ℕ}

open Comparison.Endpoint

variable {w a B D L δ : ℝ} {i j : Vertex} {s t : ℝ≥0}

open Response

variable {q : ℝ≥0∞} {R : ℝ}

structure Bounds (D C : ℝ) (p : ℝ≥0∞) : Prop where
  point : ∀ {n : ℕ} {i}, InRange n D i → NormBound process (raw i) p (C*beta n)
  step : ∀ {n : ℕ} {i j h}, InRange n D i → InRange n D j → 1 ≤ h → Step i j h →
    NormBound process (raw i - raw j) p (C*beta h)

theorem InRange.identify (h : InRange n D i) :
    raw i = passage i.2.1 i.2.2.2 i.1 i.2.2.1 := by
  funext ρ
  rw [raw,ite_eq_left h.forward]
  rfl

theorem norm_bounds (h : Hypotheses) (hD : 1 ≤ D) (hq : 1 ≤ q) (hq' : q ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ Bounds D C q := by
  obtain ⟨C,p,hC,_,hv⟩ := h.values hD
  obtain ⟨C',p',hC',_,hi⟩ := h.increments hD
  obtain ⟨U,hU,hu⟩ := norms_of_exponential (μ := process) hq hq' hC p
  obtain ⟨V,hV,hv'⟩ := norms_of_exponential (μ := process) hq hq' hC' p'
  refine ⟨max (U*D) V,lt_max_iff.mpr (Or.inr hV),?_,?_⟩
  · intro n i ha
    rw [ha.identify]
    have hb := zero_lt_one.trans_le (beta_one_le (duration i.2.1 i.2.2.2))
    apply (hu hb (measurable_passage _ _ _ _)
      (fun r hr => hv r hr _ _ _ _ ha.radius)).mono
    apply (mul_le_mul_of_nonneg_left ha.span hU.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (beta_one_le _))
  intro n i j t ha hb ht hd
  rw [ha.identify,hb.identify]
  have ht' := zero_lt_one.trans_le (beta_one_le t)
  apply (hv' ht' ((measurable_passage _ _ _ _).sub (measurable_passage _ _ _ _))
    (fun r hr => hi r hr t ht _ _ _ _ (Int.cast_lt.mpr ha.forward)
      (Int.cast_lt.mpr hb.forward) hd.first hd.last _ _ _ _ ha.radius hb.radius
      hd.start hd.finish)).mono
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht'.le

theorem rescale {f : Timeline → ℝ} (ha : 0 < a) (h : NormBound process f q C)
    (hc : C ≤ D*a) :
    eLpNorm ((-a⁻¹) • f) q process ≤ ENNReal.ofReal D := by
  have he := h.bound
  rw [← toReal_eLpNorm] at he
  have hx := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_toReal h.finite.eLpNorm_ne_top] at hx
  rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal_abs,abs_neg,abs_of_pos (inv_pos.mpr ha)]
  apply (mul_le_mul_right hx _).trans
  rw [← ENNReal.ofReal_mul (by positivity),inv_mul_eq_div]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ ha).mpr hc)

theorem decay_bound (h : Bounds D C q) (hq : 1 ≤ q) (hC : 0 < C)
    (hu : Units n w a B) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hr : ∀ s : ℝ≥0, 1 ≤ s → s ≤ n → beta s ≤ R*((s:ℝ)/n)^α*beta n)
    (hα : 0 < α) (hi : InRange n D i) (hj : InRange n D j) :
    NormBound process (raw i - raw j) q
      (2*C*R*B^α*dist (embed w n i) (embed w n j)^α * beta n) := by
  have hb := zero_lt_one.trans_le hB
  have hr' := zero_lt_one.trans_le hR
  have hn := zero_lt_one.trans_le (beta_one_le n)
  let d := dist (embed w n i) (embed w n j)
  have hd : 0 ≤ d := dist_nonneg
  by_cases hij : i = j
  · subst j
    rw [sub_self]
    exact ⟨MemLp.zero,by rw [lpNorm_zero]; positivity⟩
  rcases le_total (B*d) 1 with hs|hs
  · obtain ⟨s,hu',hv,he,hg⟩ := hu.resolve hB hij (show dist _ _ ≤ d from le_rfl) hs
    apply (h.step hi hj hu' hg).mono
    have he' : (s:ℝ)/n = B*d := by
      rw [he,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hu.time).ne']
    have hl := hr s hu' hv
    rw [he',Real.mul_rpow hb.le hd] at hl
    apply (mul_le_mul_of_nonneg_left hl hC.le).trans
    change _ ≤ 2*C*R*B^α*d^α*beta n
    linarith only [show 0 ≤ C*(R*(B^α*d^α)*beta n) from by positivity]
  apply ((h.point hi).sub (h.point hj) hq).mono
  have hl := Real.one_le_rpow hs hα.le
  rw [Real.mul_rpow hb.le hd] at hl
  have hm := one_le_mul_of_one_le_of_one_le hR hl
  change _ ≤ 2*C*R*B^α*d^α*beta n
  linarith only [mul_le_mul_of_nonneg_right hm (mul_pos hC hn).le]

end
end KPZ.Intrinsic
