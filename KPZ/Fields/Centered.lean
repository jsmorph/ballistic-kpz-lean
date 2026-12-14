module

public import KPZ.Fields.MeanStep
public import KPZ.Fields.WindowLower

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

/-- The centered fixed-pair tail in the half-speed cone, in the weaker square-root form. -/
def CenteredTail : Prop :=
  ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
    ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ → ∀ x : ℤ, |(x : ℝ)| ≤ t/2 →
      (clocks t).real {ω | C * u^p * √(beta t * (B t x + beta t)) <
        |Q0 t 0 x ω - B t x|} ≤ C * exp (-u)

def NearMean : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ,
    |(x : ℝ)| ≤ 32 * spatialWidth t → B t x ≤ D * beta t

theorem young_bound {Y X Z ε : ℝ} (h : Y^2 ≤ X*Z) (hε : 0 < ε) (hz : 0 < Z) :
    Y ≤ ε*X + Z/ε := by
  apply le_of_mul_le_mul_left _ (mul_pos hε hz)
  have he := mul_le_mul_of_nonneg_left h (sq_nonneg ε)
  rw [mul_add,mul_assoc ε Z (Z/ε),mul_left_comm ε Z (Z/ε),mul_div_cancel₀ _ hε.ne']
  nlinarith only [he,sq_nonneg (ε*Y-Z),sq_nonneg Z,sq_nonneg (ε*Y)]

private theorem centered_error {C p u ε : ℝ} (hC : 0 < C) (hp : 0 < p) (hu : 1 ≤ u)
    (hε : 0 < ε) (hε' : ε ≤ 1) (t : ℝ≥0) (x : ℤ) :
    C * u^p * √(beta t * (B t x + beta t)) ≤
      ε*B t x + (1+C^2)*beta t * u^(2*p)/ε := by
  have hb := beta_pos t
  have hu₀ := zero_lt_one.trans_le hu
  have h : (C * u^p * √(beta t * (B t x + beta t)))^2 ≤
      (B t x + beta t) * (C^2 * beta t * u^(2*p)) := by
    rw [mul_pow,sq_sqrt (mul_nonneg hb.le (add_nonneg (B_nonneg _ _) hb.le)),
      mul_comm (2 : ℝ) p,rpow_mul hu₀.le,rpow_two]
    exact le_of_eq (by ring)
  apply (young_bound h hε (by positivity)).trans
  rw [mul_add ε,add_assoc]
  apply add_le_add le_rfl
  have h₁ := one_le_rpow hu (mul_pos (show (0 : ℝ) < 2 by norm_num) hp).le
  have h₂ := (pow_le_one₀ hε.le hε' (n := 2)).trans h₁
  field_simp
  linarith

theorem CenteredTail.relative (h : CenteredTail) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ → ∀ x : ℤ, |(x : ℝ)| ≤ t/2 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (clocks t).real {ω | ε*B t x + C*beta t*u^p/ε < |Q0 t 0 x ω - B t x|} ≤
          C * exp (-u) := by
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := h
  refine ⟨1+C^2,2*p,δ,by positivity,by positivity,hδ,?_⟩
  filter_upwards [h] with t h u hu hu' x hx ε hε hε'
  have hc : C ≤ 1+C^2 := by nlinarith [sq_nonneg (C-1)]
  apply le_trans _ ((h u hu hu' x hx).trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le))
  apply measureReal_mono _ (measure_ne_top _ _)
  exact fun _ he => lt_of_le_of_lt (centered_error hC hp hu hε hε' t x) he

theorem CenteredTail.near (h : CenteredTail) (ha : AngularContraction) (hm : NearMean) :
    NearUpper := by
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := h.relative
  obtain ⟨D,hD,hm⟩ := hm
  obtain ⟨_,_,ha⟩ := ha.shape
  let A := C + 2*D + 6
  have hA : 0 < A := by unfold A; positivity
  have hg := cone_accuracy (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (1/2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1/8 : ℝ)+1/2 < 3/4) (by norm_num)
  refine ⟨A,p,min δ (1/8),hA,hp,by positivity,?_⟩
  filter_upwards [h,hm,ha,hg,eventually_ge_atTop 1] with t h hm ha hg ht u hu hu' x y hxy
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp' := zero_lt_one.trans_le ht'
  have hb := beta_pos t
  have hu₁ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_left _ _))
  have hu₂ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_right _ _))
  have hd : |((y-x : ℤ) : ℝ)| ≤ 32*spatialWidth t := by rwa [Int.cast_sub]
  have hz := (ha _ hd).1
  have hv : |((y-x : ℤ) : ℝ)| ≤ t/2 := by
    rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos hp',div_le_iff₀ hp'] at hz
    linarith
  apply (affordable_shift _ _ _ _).trans
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add
    (h _ hu hu₁ _ hv 1 zero_lt_one le_rfl) (hg _ hu hu₂)).trans ?_))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hw
    by_contra he
    have h₁ := le_of_not_gt (show ¬1 * B t (y-x) + C * beta t * u^p / 1 <
        |Q0 t 0 (y-x) ω - B t (y-x)| from fun e => he (.inl e))
    have h₂ : ConeAccurate t 0 (1/2) (1*(t : ℝ)^(3/4 : ℝ)) ω :=
      by_contra fun hn => he (.inr hn)
    obtain ⟨k,hk,_⟩ := h₂ 0 (y-x) (by simp) hz
    apply hw
    refine ⟨k,hk,?_⟩
    rw [Q0,score0_eq hk,one_mul,div_one] at h₁
    have he' := mul_le_mul_of_nonneg_left (one_le_rpow hu hp.le) (mul_pos hD hb).le
    have h₄ := mul_pos hb (rpow_pos_of_pos (zero_lt_one.trans_le hu) p)
    unfold A
    linarith only [(abs_le.mp h₁).2,hm _ hd,he',h₄]
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold A; linarith) (exp_pos _).le

theorem CenteredTail.point (h : CenteredTail) (hg : BetaGrowth) (ha : AngularContraction)
    (hw : WindowTail) (hm : MeanStep) : PointTail := by
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := h.relative
  obtain ⟨K,hK,hk⟩ := hm.relative hg ha hw
  let D := 32*C + 2*K
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,p,δ,hD,hp,hδ,?_⟩
  filter_upwards [h,hk,eventually_gt_atTop 0] with t h hk ht u hu hu' x
  have hp' := NNReal.coe_pos.mpr ht
  have hb := beta_pos t
  by_cases hv : |(x : ℝ)| ≤ t/2
  · have hc := h _ hu hu' _ hv (1/32) (by norm_num) (by norm_num)
    apply le_trans _ (hc.trans (mul_le_mul_of_nonneg_right (show C ≤ D by unfold D; linarith)
      (exp_pos _).le))
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hw'
    by_contra he
    have hh := le_of_not_gt (show ¬1/32 * B t x + C * beta t * u^p / (1/32) <
        |Q0 t 0 x ω - B t x| from he)
    apply hw'
    intro hz hs
    have h₀ := hk x hz hs
    have hn := shapeCost_nonneg (hz.trans (by norm_num))
    have he' := mul_le_mul_of_nonneg_left (one_le_rpow hu hp.le) (mul_pos hK hb).le
    unfold D
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hh,abs_le.mp h₀,hn,he',mul_pos hK hb]
  · have he : {ω | ¬NearTest t 0 x (D*beta t*u^p) ω} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ω hn
      apply hn
      intro hz
      rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos hp',div_le_iff₀ hp'] at hz
      exact (hv (by linarith)).elim
    rw [he,measureReal_empty]
    positivity

end
end KPZ.Fields
