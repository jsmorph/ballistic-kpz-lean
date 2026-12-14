module

public import KPZ.Fields.PowerBounds
public import KPZ.Fields.EscapeStep

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

variable {D q δ u : ℝ} {t : ℝ≥0}

/-- Absolute cost and reachability for all pairs in a symmetric window. -/
def Window (t : ℝ≥0) (R E : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x : ℝ)| ≤ R → |(y : ℝ)| ≤ R →
    passageScore x y ω ≠ ⊥ ∧ |Q0 t x y ω| ≤ E

theorem window_measurable (t : ℝ≥0) (R E : ℝ) : MeasurableSet {ω | Window t R E ω} := by
  simp only [Window,Set.ofPred_forall,Set.ofPred_and]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (measurable_unreachable _ _).compl.inter
        (measurableSet_le (continuous_abs.measurable.comp (measurable_Q0 _ _ _)) measurable_const)

private theorem CostControl.window {R A B : ℝ} {ω : Slice} (h : CostControl t (1/2) B ω)
    (ht : 0 < t) (hR : 0 ≤ R) (hR' : R ≤ t/4)
    (hS : ∀ x y : ℤ, |(x : ℝ)| ≤ R → |(y : ℝ)| ≤ R → shapeCost t x y ≤ A) :
    Window t R (2*A+B) ω := by
  intro x y hx hy
  have hd : |(y : ℝ)-x| ≤ t/2 := by linarith [abs_sub (y : ℝ) x]
  obtain ⟨he,hq⟩ := AccuratePair.iff.mp (h x y (by linarith) hd)
  have hp := NNReal.coe_pos.mpr ht
  have hn := shapeCost_nonneg (t := t) (x := x) (y := y)
    (by rw [abs_div,abs_of_pos hp,div_le_one hp]; linarith)
  have h₁ := hS _ _ hx hy
  have h₂ := hS 0 x (by simpa) hx
  refine ⟨he,abs_le.mpr ?_⟩
  constructor <;> linarith only [h₁,h₂,hn,abs_le.mp hq]

theorem window_bounds (ha : AngularContraction) (hc : CenteredTail) (hg : BetaGrowth)
    (hD : 1 ≤ D) (hq : 0 ≤ q) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
        (clocks t).real {ω | ¬Window t (D*u^q*spatialWidth t) (C*beta t*u^p) ω} ≤
          C*exp (-u) := by
  have hw := ((hc.near ha (near_mean ha hc hg)).fan hg).window hg
  obtain ⟨L,P,d,hL,hP,hd,h⟩ := poly_shape hw ha hD hq
  obtain ⟨C,p,δ,hC,hp,hδ,h'⟩ := (relative_of_growth ha hc hg
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by norm_num : (1/2:ℝ) < 1)).control (by norm_num)
  refine ⟨2*L+C,max p P,min δ d,by positivity,lt_max_of_lt_left hp,lt_min hδ hd,?_⟩
  filter_upwards [h,h',eventually_ge_atTop 1] with t h h' ht u hu hu'
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hv := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_left _ _))
  obtain ⟨hR,hS⟩ := h _ hu (hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_right _ _)))
  apply le_trans _ ((h' u hu hv).trans (mul_le_mul_of_nonneg_right
    (by linarith : C ≤ 2*L+C) (exp_pos _).le))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hn he
  apply hn
  have ht₀ := zero_lt_one.trans_le ht
  have h₁ := zero_le_one.trans hD
  have h₂ := zero_le_one.trans hu
  have hh := he.window ht₀ (mul_nonneg (by positivity) (spatialWidth_pos ht₀).le) hR hS
  intro x y hx hy
  have hw' := hh _ _ hx hy
  refine ⟨hw'.1,hw'.2.trans ?_⟩
  linarith only [larger_error t hL le_rfl (le_max_right p P) hu,
    larger_error t hC le_rfl (le_max_left p P) hu]

theorem long_time (ht : 1 ≤ t) (hδ : 0 < δ) (hu : 1 ≤ u) :
    ∃ s : ℝ≥0, t ≤ s ∧ u ≤ (s : ℝ)^δ ∧ beta s ≤ u^(1/δ)*beta t := by
  let L : ℝ≥0 := ⟨u^(1/δ),rpow_nonneg (zero_le_one.trans hu) _⟩
  have hL : 1 ≤ L := NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_one]
    exact one_le_rpow hu (by positivity))
  refine ⟨L*t,le_mul_of_one_le_left (by positivity) hL,?_,
    beta_scale_upper (zero_lt_one.trans_le ht) hL⟩
  rw [NNReal.coe_mul,mul_rpow L.coe_nonneg t.coe_nonneg,show (L:ℝ) = u^(1/δ) from rfl,
    ← rpow_mul (zero_le_one.trans hu),one_div_mul_cancel hδ.ne',rpow_one]
  exact le_mul_of_one_le_right (zero_le_one.trans hu)
    (one_le_rpow (by exact_mod_cast ht) hδ.le)

end
end KPZ.Fields
