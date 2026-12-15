module

public import KPZ.Drift.Control
public import KPZ.Profiles.Shape

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

theorem width_le (hl : Converges ρ κ A₀ W₀ σ ν) (ht : τ.val ≤ T) :
    W₀ τ ≤ (T+1)*A₀ τ := by
  have ha := hl.height_pos τ
  rcases le_total τ unitTime with h|h
  · have hh := hl.compare _ _ h
    rw [hl.height_unit,hl.width_unit,div_le_div_iff₀ ha (hl.width_pos τ),one_mul,one_mul] at hh
    exact hh.trans (le_mul_of_one_le_left ha.le (by linarith [T.coe_nonneg]))
  have hh := (Profiles.width.limits hl.large hl.space).2.2.2 _ _ h
  rw [hl.width_unit,show unitTime.val = 1 from rfl,one_mul,mul_one] at hh
  exact (hh.trans ht).trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (hl.height_unit.symm.le.trans (hl.height_mono h))))

theorem deterministic (hl : Converges ρ κ A₀ W₀ σ ν) (hd : CostLimit κ d) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ (τ : Time) (x y : ℝ),
      1 < radius (W₀ τ) x y →
        c*(radius (W₀ τ) x y)^(1+2*η)*A₀ τ ≤ τ.val*d ((y-x)/τ.val) := by
  obtain ⟨c,η,hc,hη,h⟩ := hd.lower hl.large
  refine ⟨c,η/2,hc,half_pos hη,fun τ x y hr => ?_⟩
  have ht : 0 < τ.val := τ.property
  have hw := hl.width_pos τ
  have hm : 1 ≤ |x-y|/W₀ τ := (lt_of_not_ge fun he =>
    hr.not_ge (max_le le_rfl he)).le
  have hh := h _ _ (div_pos hw ht)
    (div_le_div_of_nonneg_right ((one_le_div hw).mp hm) ht.le)
  rw [div_div_div_cancel_right₀ ht.ne'] at hh
  rw [radius,max_eq_right hm,mul_div_cancel₀ η (by norm_num : (2:ℝ) ≠ 0),
    ← hd.radial ((y-x)/τ.val),abs_div,abs_sub_comm y x,abs_of_pos ht,← hd.units hl τ]
  rw [mul_left_comm _ τ.val]
  exact mul_le_mul_of_nonneg_left hh ht.le

theorem drift (hl : Converges ρ κ A₀ W₀ σ ν) (ht : τ.val ≤ T)
    (hu : 1 ≤ u) (hp : 0 < p) (hη : 0 < η) (hg : LipschitzWith A g)
    (hf : |f x-f y| ≤ C*u^p*(radius (W₀ τ) x y)^(1+η)*A₀ τ) :
    |(f+g) x-(f+g) y| ≤
      (C+A*(T+1))*u^p*(radius (W₀ τ) x y)^(1+η)*A₀ τ := by
  have ha := hl.height_pos τ
  have hw := hl.width_pos τ
  have hr := radius_one (W₀ τ) x y
  have hv := (displacement hw x y).trans (mul_le_mul_of_nonneg_left
    (width_le hl ht) (zero_le_one.trans hr))
  have he := hg.dist_le_mul x y
  rw [Real.dist_eq,Real.dist_eq] at he
  have hs : radius (W₀ τ) x y ≤ u^p*(radius (W₀ τ) x y)^(1+η) := by
    have hh := rpow_le_rpow_of_exponent_le hr (le_add_of_nonneg_right hη.le (a := 1))
    rw [rpow_one] at hh
    exact hh.trans (le_mul_of_one_le_left (by positivity) (one_le_rpow hu hp.le))
  have hm := he.trans (mul_le_mul_of_nonneg_left (hv.trans
    (mul_le_mul_of_nonneg_right hs (by positivity))) A.coe_nonneg)
  rw [ContinuousMap.add_apply,ContinuousMap.add_apply,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hf hm).trans_eq (by ring))

theorem envelope (hC : 0 < C) (hp : 0 < p) (hu : 1 ≤ u)
    (hw : 0 < W₀ τ) (ha : 0 < A₀ τ) (h : ShapeAt A₀ W₀ d (1/2) C p τ z u w.2)
    (hy : |y-z| ≤ W₀ τ) (x : ℝ) :
    |fieldAt w.2 0 τ.val τ.property x y + τ.val*d ((y-x)/τ.val)| ≤
      (1/2)*(τ.val*d ((y-x)/τ.val)) + C*3^p*u^p*A₀ τ := by
  have hl := log_le_sub_one_of_pos (show 0 < 2+|y-z|/W₀ τ by positivity)
  have hv := (div_le_one hw).mpr hy
  have hv' := log_nonneg (show 1 ≤ 2+|y-z|/W₀ τ by
    linarith [div_nonneg (abs_nonneg (y-z)) hw.le])
  have he := rpow_le_rpow (by linarith : 0 ≤ u+log (2+|y-z|/W₀ τ))
    (by linarith : u+log (2+|y-z|/W₀ τ) ≤ 3*u) hp.le
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 3) (zero_le_one.trans hu)] at he
  rw [mul_assoc C]
  exact (h x y y (.inr rfl)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hC.le) ha.le))

theorem combine (hM : 0 < M) (hD : 0 < D) (hη : 0 < η) (hu : 1 ≤ u)
    (hr : 1 ≤ r) (ha : 0 < a) (p q : ℝ) :
    M*u^p*r^(1+η)*a + 2*(D*u^q*a) ≤ (M+2*D)*u^(max p q)*r^(1+η)*a := by
  have hu' := zero_lt_one.trans_le hu
  have hr' := zero_lt_one.trans_le hr
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu (le_max_left p q))
      hM.le) (show 0 ≤ r^(1+η) by positivity)) ha.le
  have h₂ : D*u^q ≤ D*u^(max p q)*r^(1+η) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hu (le_max_right p q)) hD.le)
    exact le_mul_of_one_le_right (by positivity) (one_le_rpow hr (by positivity))
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ ha.le]

theorem control (hd : CostLimit κ d) (hM : 0 < M) (hD : 0 < D)
    (hη : 0 < η) (hu : 1 ≤ u) (ha : 0 < A₀ τ)
    (hcost : ∀ x : ℝ, 1 < radius (W₀ τ) x y →
      c*(radius (W₀ τ) x y)^(1+2*η)*A₀ τ ≤ τ.val*d ((y-x)/τ.val))
    (hprofile : ∀ x : ℝ,
      |w.1 x-w.1 y| ≤ M*u^p*(radius (W₀ τ) x y)^(1+η)*A₀ τ)
    (hfield : ∀ x : ℝ,
      |fieldAt w.2 0 τ.val τ.property x y + τ.val*d ((y-x)/τ.val)| ≤
        (1/2)*(τ.val*d ((y-x)/τ.val)) + D*u^q*A₀ τ) :
    Control A₀ W₀ (M+2*D) (max p q) (c/2) η τ u w y := by
  have hu' := zero_lt_one.trans_le hu
  have hv : |offer τ w y y-w.1 y| ≤ D*u^q*A₀ τ := by
    rw [offer,add_sub_cancel_left]
    simpa only [sub_self,zero_div,hd.zero,mul_zero,add_zero,zero_add] using hfield y
  have hD' : 0 < D*u^q*A₀ τ := by positivity
  constructor
  · have hh := combine hM hD hη hu (le_refl 1) ha p q
    rw [one_rpow,mul_one,mul_one] at hh
    linarith only [hv,hh,hD',show 0 < M*u^p*A₀ τ by positivity]
  intro x hx
  have hh := combine hM hD hη hu (radius_one (W₀ τ) x y) ha p q
  have ht := (abs_le.mp (hfield x)).2
  have hp := (abs_le.mp (hprofile x)).2
  have hc := mul_nonneg (le_of_lt τ.property) (hd.nonneg ((y-x)/τ.val))
  constructor
  · rw [offer]
    linarith only [hh,ht,hp,hD',hc]
  intro hr
  apply le_of_mul_le_mul_right _ ha
  simp only [offer] at hx hv
  linarith only [hh,ht,hp,hx,(abs_le.mp hv).1,hcost x hr]

end
end KPZ.Drift
