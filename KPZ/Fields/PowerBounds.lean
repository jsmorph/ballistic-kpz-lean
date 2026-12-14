module

public import KPZ.Fields.Direction

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

variable {q D : ℝ}

theorem AngularContraction.power (ha : AngularContraction) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop,
      (t : ℝ)^η * angularWidth t ≤ C := by
  obtain ⟨r,hr,hr',h⟩ := ha.geometric
  obtain ⟨η,hη,hη'⟩ := small_exponent hr'
  obtain ⟨T,hT,h⟩ := ((eventually_gt_atTop 0).and h).exists
  have hp := NNReal.coe_pos.mpr hT
  have hw := angularWidth_pos hT
  refine ⟨η,(2*T:ℝ)^η*2*angularWidth T,hη,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near ((one_le_div hp).mpr (NNReal.coe_le_coe.mpr ht))
    (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp,pow_succ] at h₂
  have h₃ : dyadic T n ≤ t := NNReal.coe_le_coe.mp (by rwa [dyadic_real])
  have h₄ := (angularWidth_antitone (hT.trans_le (le_dyadic T n)) h₃).trans (h n).1
  apply (mul_le_mul (rpow_le_rpow t.coe_nonneg h₂.le hη.le) h₄
    (angularWidth_pos (hT.trans_le ht)).le (by positivity)).trans
  rw [mul_assoc ((2:ℝ)^n) 2,mul_rpow (by positivity) (by positivity),
    ← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),mul_comm (n:ℝ),
    rpow_mul_natCast (by norm_num)]
  have h₅ := pow_le_one₀ (by positivity) hη'.le (n := n)
  rw [mul_pow] at h₅
  linarith only [mul_le_mul_of_nonneg_right h₅ (show
    0 ≤ (2*T:ℝ)^η*2*angularWidth T by positivity)]

theorem AngularContraction.cone (ha : AngularContraction) (hD : 0 < D) (hq : 0 ≤ q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
      D * u^q * angularWidth t ≤ 1 := by
  obtain ⟨η,C,hη,hC,h⟩ := ha.power
  let δ := η/(q+1)
  have hq' : 0 < q+1 := by linarith
  have hδ := div_pos hη hq'
  refine ⟨δ,hδ,?_⟩
  have ht := (tendsto_rpow_atTop hδ).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [h,ht.eventually_ge_atTop (D*C),eventually_gt_atTop 0]
    with t h he ht u hu hu'
  have hw := angularWidth_pos ht
  have hp := NNReal.coe_pos.mpr ht
  have h₁ := mul_le_mul_of_nonneg_right (rpow_le_rpow (zero_le_one.trans hu) hu' hq)
    (mul_pos hD hw).le
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp δ)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (rpow_pos_of_pos hp δ).le
  have h₃ : (t:ℝ)^δ * ((t:ℝ)^δ)^q = (t:ℝ)^η := by
    rw [← rpow_mul hp.le,← rpow_add hp]
    congr 1
    unfold δ
    field_simp
    ring
  change D*C ≤ (t:ℝ)^δ at he
  linarith only [h₂,congrArg (fun z => z*(D*angularWidth t)) h₃,
    mul_le_mul_of_nonneg_left h hD.le,he]

private theorem loss_power_two {w A : ℝ} {k : ℕ} (hw : 0 < w) (ha : A ≤ (2:ℝ)^k)
    (h : ∀ z : ℝ, 0 < z → z ≤ 1/2 → loss (2*z) ≤ A * loss z)
    (n : ℕ) (hn : 2^n*w ≤ 1) :
    loss (2^n*w) ≤ ((2:ℝ)^n)^k * loss w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hn
    have hz : 0 < 2^n*w := by positivity
    have hz' : 2^n*w ≤ 1/2 := by linarith
    rw [pow_succ',mul_assoc,mul_pow,mul_assoc]
    apply (h _ hz hz').trans
    exact mul_le_mul ha (ih (by linarith)) (loss_nn hz.le (by linarith)) (by positivity)

theorem WindowTail.upper_power (hw : WindowTail) :
    ∃ k : ℕ, 0 < k ∧ ∀ {w z R : ℝ}, 0 < w → 1 ≤ R → 2*R*w ≤ 1 → |z| ≤ R*w →
      loss z ≤ (2*R)^k * loss w := by
  obtain ⟨A,_,h⟩ := hw.doubling
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max A 1) (by norm_num : (1 : ℝ) < 2)
  have h₀ := (le_max_right _ _).trans_lt hk
  refine ⟨k,Nat.pos_of_ne_zero fun he => by simp [he] at h₀,?_⟩
  intro w z R hw hR hr hz
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hR (by norm_num : (1:ℝ) < 2)
  have h₁ : (2:ℝ)^(n+1) ≤ 2*R := by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hn zero_le_two
  have h₂ := (mul_le_mul_of_nonneg_right h₁ hw.le).trans hr
  rw [← loss_abs z]
  apply (loss_increase (abs_nonneg _) (hz.trans (mul_le_mul_of_nonneg_right hn'.le hw.le)) h₂).trans
  apply (loss_power_two hw ((le_max_left _ _).trans hk.le) h _ h₂).trans
  have h₃ := (le_mul_of_one_le_left hw.le (by linarith : 1 ≤ 2*R)).trans hr
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ k) (loss_nn hw.le h₃)

theorem poly_shape (hw : WindowTail) (ha : AngularContraction) (hD : 1 ≤ D) (hq : 0 ≤ q) :
    ∃ C P δ : ℝ, 0 < C ∧ 0 ≤ P ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
        D*u^q*spatialWidth t ≤ t/4 ∧ ∀ x y : ℤ,
        |(x : ℝ)| ≤ D*u^q*spatialWidth t → |(y : ℝ)| ≤ D*u^q*spatialWidth t →
          shapeCost t x y ≤ C * beta t * u^P := by
  have hD' := zero_lt_one.trans_le hD
  obtain ⟨k,_,h⟩ := hw.upper_power
  obtain ⟨δ,hδ,h₀⟩ := ha.cone (show 0 < 4*D by positivity) hq
  refine ⟨(4*D)^k,q*k,δ,by positivity,by positivity,hδ,?_⟩
  filter_upwards [h₀,eventually_gt_atTop 0] with t he ht u hu hu'
  have hp := NNReal.coe_pos.mpr ht
  have hu₀ := zero_lt_one.trans_le hu
  have h₁ := he u hu hu'
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
  have hh : D*u^q*spatialWidth t ≤ t/4 := by unfold spatialWidth; linarith only [h₂]
  refine ⟨hh,?_⟩
  intro x y hx hy
  let R := 2*D*u^q
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_rpow hu hq)
  have hz : |((y : ℝ)-x)/t| ≤ R*angularWidth t := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    unfold R
    unfold spatialWidth at hx hy
    linarith only [abs_sub (y : ℝ) x,hx,hy]
  have h₃ := h (angularWidth_pos ht) hr (by unfold R; linarith only [h₁]) hz
  apply (mul_le_mul_of_nonneg_left h₃ hp.le).trans
  rw [mul_left_comm]
  have h₄ := loss_width_le (beta_div_pos ht).le
  have h₅ : (t : ℝ) * loss (angularWidth t) ≤ beta t := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp h₄
  apply (mul_le_mul_of_nonneg_left h₅ (by unfold R; positivity : 0 ≤ (2*R)^k)).trans_eq
  rw [show 2*R = (4*D)*u^q by unfold R; ring,mul_pow,rpow_mul_natCast hu₀.le]
  ring

end
end KPZ.Fields
