module

public import KPZ.Reference.Convergence
public import KPZ.Jump.Control.Oscillation

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}

open Comparison.Endpoint

theorem width {T : ℝ≥0} (ht : τ.val ≤ T) :
    canonicalWidth τ ≤ (T+1)*canonicalHeight τ := by
  have hh := canonicalHeight_pos τ
  have hs : canonicalHeight τ ≤ T+1 := by
    rcases le_total (canonicalHeight τ) 1 with he|he
    · exact he.trans (le_add_of_nonneg_left T.coe_nonneg)
    have hu := le_self_pow₀ he (show 3 ≠ 0 by decide)
    rw [canonicalHeight_cube] at hu
    exact (hu.trans ht).trans (le_add_of_nonneg_right zero_le_one)
  rw [canonicalWidth_sq,pow_two]
  exact mul_le_mul_of_nonneg_right hs hh.le

theorem cost (τ : Time) (x y : ℝ) (hr : 1 < Drift.radius (canonicalWidth τ) x y) :
    1*(Drift.radius (canonicalWidth τ) x y)^(1+2*(1/2:ℝ))*canonicalHeight τ ≤
      τ.val*squareCost ((y-x)/τ.val) := by
  have hm : 1 ≤ |x-y|/canonicalWidth τ := le_of_not_gt fun he =>
    hr.not_ge (max_le le_rfl he.le)
  have hh := canonicalHeight_pos τ
  rw [Drift.radius,max_eq_right hm,show 1+2*(1/2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,squareCost_apply,div_pow,sq_abs,canonicalWidth_sq,div_pow,
    ← canonicalHeight_cube τ,sub_sq_comm y x]
  exact le_of_eq (by field_simp)

theorem wide_tail (h : Brownian.Law σ 2) : WideTail σ canonicalHeight canonicalWidth := by
  refine ⟨4*exp 1,1,by positivity,zero_lt_one,fun t z r u hr hu => ?_⟩
  have hw := canonicalWidth_pos t
  have ha := canonicalHeight_pos t
  have hr' := zero_lt_one.trans_le hr
  let a := z-r*canonicalWidth t
  let d := 2*r*canonicalWidth t
  have hd : 0 < d := by unfold d; positivity
  have hs : √d ≤ 2*r*canonicalHeight t := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    unfold d
    rw [canonicalWidth_sq,mul_pow]
    gcongr
    exact le_self_pow₀ (by linarith) (by decide)
  apply (Jump.local_oscillation h a u hd).imp
  intro f hf x hx
  have hx' : x ∈ Icc a (a+d) := by
    rw [abs_le] at hx
    unfold a d
    constructor <;> linarith
  have hz : z ∈ Icc a (a+d) := by
    unfold a d
    constructor <;> linarith [mul_pos hr' hw]
  rw [Real.rpow_one]
  apply (abs_sub_le (f x) (f a) (f z)).trans
  rw [abs_sub_comm (f a)]
  refine (add_le_add (hf x hx') (hf z hz)).trans ?_
  have ht := mul_le_mul_of_nonneg_right hs (zero_le_one.trans hu)
  have hh := le_mul_of_one_le_left (show 0 ≤ 4*u*r*canonicalHeight t by positivity)
    (one_le_exp_iff.mpr zero_le_one)
  linarith only [ht,hh]

theorem current_bound (hb : Brownian.Law σ 2) (hs : Flat.Growth σ)
    (hQ : Laws.Limit Q) (hc : Coercivity Q) (hq : QuadraticShape Q) :
    CurrentBound σ Q :=
  current_of (wide_tail hb) canonicalHeight_pos canonicalWidth_pos
    (fun ht => width ht) (optimized hs hQ hc)
    (d := squareCost) (by simp) (fun x => sq_nonneg x) zero_lt_one
    (half_pos zero_lt_one) cost (hq (1/2) (by norm_num))

theorem mean_linear (hb : Brownian.Law σ 2) (hs : Flat.Growth σ)
    (hQ : Laws.Limit Q) (hc : Coercivity Q) (hq : QuadraticShape Q)
    (ha : Approximation Q) :
    LinearCurrent σ Q (fun p => TiltLaw.mean σ Q p unitTime) := by
  intro t p
  have hp := linearDrift_lipschitz (Real.le_coe_toNNReal |p|)
  have he := current_bound hb hs hQ hc hq
  refine TiltLaw.additive (TiltLaw.mean σ Q p) ?_ ?_ t
  · intro α β
    refine TiltLaw.mean_add_of hQ (ha.stationary hb hs hQ hc α p) (fun τ => ?_) (fun τ => ?_) β
    · filter_upwards [optimized hs hQ hc] with w hw
      exact hw τ _ hp
    obtain ⟨_,_,hu⟩ := Jump.normalized_norms he |p|.toNNReal τ.val.toNNReal
      (q := 1) le_rfl (by simp)
    exact (hu τ (le_coe_toNNReal _) 0 _ hp).finite.integrable le_rfl
  obtain ⟨C,hC,hu⟩ := Jump.normalized_norms he |p|.toNNReal 1 (q := 1) le_rfl (by simp)
  refine ⟨C,fun τ ht => ?_⟩
  have hh : canonicalHeight τ ≤ 1 := Real.rpow_le_one τ.property.le ht (by norm_num)
  exact ((hu τ (by simpa using ht) 0 _ hp).mean le_rfl).trans
    (mul_le_of_le_one_right (zero_le_one.trans hC) hh)

end
end KPZ.Reference
