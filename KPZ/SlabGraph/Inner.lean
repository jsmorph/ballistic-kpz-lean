module

public import KPZ.SlabGraph.Extreme
public import KPZ.Response.WalkTails

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open Barrier
variable {m : ℕ} {ω : Slice}

open Response
variable {γ δ₀ p ξ : ℝ}

def CenteredEstimate (s : ℕ) (a b q C : ℝ) : Prop :=
  ∀ x : ℤ, |(x:ℝ)| ≤ b*s → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
    NormBound (clocks s) (fun ω => Q0 s 0 x ω - B s x) p
      (C*p.toReal^q*a*(1+B s x/a)^(1/10:ℝ))

theorem CenteredEstimate.tail (h : CenteredEstimate s a b q C) (hq : 8 ≤ q)
    (hC : 1 ≤ C) (ha : 0 < a) (hx : |(x:ℝ)| ≤ b*s) (hu : 1 ≤ u) :
    Except (clocks s) (exp (-u)) fun ω => |Q0 s 0 x ω - B s x| ≤
      (exp 1*C*3^q)*u^q*a*(1+B s x/a)^(1/10:ℝ) := by
  let j := ⌈2*u⌉₊
  let D := 1+B s x/a
  have hD : 1 ≤ D := le_add_of_nonneg_right (div_nonneg (B_nonneg _ _) ha.le)
  have hj : 2*u ≤ j := Nat.le_ceil _
  have hj' : 2 ≤ j := by exact_mod_cast (by linarith : (2:ℝ) ≤ j)
  have hj₀ : 0 < j := by omega
  have hv : (j:ℝ) ≤ 3*u := by unfold j; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*u)]
  let r := C*(j:ℝ)^q*a*D^(1/10:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hh : NormBound (clocks s) (fun ω => Q0 s 0 x ω - B s x) j (1*r) := by
    rw [one_mul]
    simpa only [ENNReal.toReal_natCast] using h x hx j (by exact_mod_cast hj') (by finiteness)
  apply le_trans _ ((hh.tail hj₀ hr (exp_pos 1)).trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    apply lt_of_le_of_lt _ (lt_of_not_ge hω)
    have hb := rpow_le_rpow (Nat.cast_nonneg j) hv (by linarith : 0 ≤ q)
    rw [mul_rpow (by norm_num) (by positivity)] at hb
    apply le_trans (b := exp 1*(C*(3^q*u^q)*a*D^(1/10:ℝ)))
    · unfold r
      gcongr
    unfold D
    exact le_of_eq (by ring)
  rw [one_pow,one_div,← exp_nat_mul,mul_one,← exp_neg]
  exact exp_le_exp.mpr (by linarith)

private theorem far_price (hb : b < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ b*s → (s:ℝ)/2 < |(x:ℝ)| →
      (s:ℝ)*loss (1/2) ≤ B s x + 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ≥0)).eventually (Fields.mean_lower hb),
    eventually_gt_atTop 0] with s hh hs x hx hx'
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hl : loss (1/2) ≤ loss ((x:ℝ)/s) := by
    rw [← loss_abs ((x:ℝ)/s),abs_div,abs_of_pos hs']
    exact loss_increase (by norm_num)
      ((le_div_iff₀ hs').mpr (by linarith)) ((div_le_one hs').mpr
        (hx.trans (mul_le_of_le_one_left hs'.le hb.le)))
  have h₁ := hh x (by simpa using hx)
  simp only [NNReal.coe_natCast] at h₁
  have h₂ := (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (half_pos (reachRate_pos hb)).le) hs'.le))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hl hs'.le]

theorem near_price (hb : b < 1) (A : ℝ) (hγ' : γ ≤ 1/10) :
    ∀ᶠ s : ℕ in atTop, ∀ a, Scale A s a → ∀ x : ℤ, |(x:ℝ)| ≤ b*s →
      1+B s x/a ≤ (s:ℝ)^γ → |(x:ℝ)| ≤ s/2 := by
  have h₀ := angular_contraction.loss_pos (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have ht := (tendsto_rpow_atTop (by linarith : 0 < 1-(γ+1/2))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [far_price hb,ht.eventually_gt_atTop (A / loss (1/2))]
    with s hh hs a ha x hx hd
  by_contra! hx'
  have hs' := zero_lt_one.trans_le ha.base
  have hp := ha.pos
  have h₁ : B s x + 1 ≤ (s:ℝ)^γ * (A * √(s:ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ha.upper (by positivity : 0 ≤ (s:ℝ)^γ))
    have hz := mul_le_mul_of_nonneg_right hd hp.le
    rw [add_mul,one_mul,div_mul_cancel₀ _ hp.ne'] at hz
    linarith [ha.one]
  have h₂ := (hh x hx hx').trans h₁
  change A / loss (1/2) < (s:ℝ)^(1-(γ+1/2)) at hs
  rw [rpow_sub hs',rpow_one,rpow_add hs',← sqrt_eq_rpow] at hs
  rw [div_lt_div_iff₀ h₀ (by positivity)] at hs
  linarith only [h₂,hs]

theorem scale_gap :
    ∀ᶠ s : ℕ in atTop, ∀ A a, Scale A s a → beta s * (s:ℝ)^(1/10:ℝ) ≤ a := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ≥0)).eventually
    (beta_power (by norm_num : (1:ℝ)/3 < 35/100) 1)] with s hh A a ha
  simp only [NNReal.coe_natCast,one_mul] at hh
  have hs' := zero_lt_one.trans_le ha.base
  apply le_trans _ ha.lower
  rw [show (45/100:ℝ) = 35/100+1/10 by norm_num,rpow_add hs']
  exact mul_le_mul_of_nonneg_right hh (by positivity)

private theorem beta_saving (hx : 0 ≤ b) (ha : 0 < a) (hb : 0 < v)
    (hs : 1 ≤ u) (hg : v*u^(1/10:ℝ) ≤ a)
    (hd : 1+b/a ≤ u^γ) (hξ : ξ < 1/2) :
    (v*(1+b/v)^ξ)*u^(1/20:ℝ) ≤ a*u^(γ/2) := by
  have h₀ : 1 ≤ 1+b/v := le_add_of_nonneg_right (div_nonneg hx hb.le)
  have h₁ : v ≤ a := (le_mul_of_one_le_right hb.le (one_le_rpow hs
    (by norm_num : (0:ℝ) ≤ 1/10))).trans hg
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le h₀ hξ.le) hb.le) (by positivity))
  rw [← sqrt_eq_rpow]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (zero_le_one.trans h₀),← rpow_mul_natCast (by positivity),
    mul_pow,← rpow_mul_natCast (by positivity)]
  norm_num
  have h₂ := mul_le_mul_of_nonneg_left hd ha.le
  rw [mul_add,mul_one,mul_div_cancel₀ _ ha.ne'] at h₂
  have h₃ := mul_le_mul hg ((add_le_add h₁ (le_refl b)).trans h₂)
    (by positivity : 0 ≤ v+b) ha.le
  rw [sq,mul_assoc v v,mul_add v,mul_one,mul_div_cancel₀ _ hb.ne']
  linarith only [h₃]

theorem small_error (hK : 1 ≤ K) (hp : 1 ≤ p) (he : 0 < ε)
    (hξ : ξ < 1/2) (hg : 2*γ*p+γ/2 < 1/20) :
    ∀ᶠ s : ℕ in atTop, ∀ A a, Scale A s a → ∀ x : ℤ,
      1+B s x/a ≤ (s:ℝ)^γ → ∀ v, 1 ≤ v → v ≤ (s:ℝ)^γ*(s:ℝ)^γ →
        K*v^p*(beta s*(1+B s x/beta s)^ξ) ≤ ε*a := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hg)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [scale_gap,ht.eventually_ge_atTop (K/ε)] with s hb hs A a ha x hx v hv hv'
  have hs₁ := ha.base
  have hs' := zero_lt_one.trans_le hs₁
  have hp' := ha.pos
  have h₁ := beta_saving (B_nonneg _ _) hp' (beta_pos _) hs₁ (hb _ _ ha) hx hξ
  have h₂ := rpow_le_rpow (zero_le_one.trans hv) hv' (zero_le_one.trans hp)
  rw [← rpow_add hs',← rpow_mul hs'.le] at h₂
  change K/ε ≤ (s:ℝ)^(1/20-(2*γ*p+γ/2)) at hs
  rw [rpow_sub hs',div_le_div_iff₀ he (by positivity),rpow_add hs',
    show 2*γ*p = (γ+γ)*p by ring] at hs
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (s:ℝ)^(1/20:ℝ))
  rw [mul_assoc (K*v^p)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hK)) h₁
    (by have := beta_pos s; have := B_nonneg s x; positivity) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right hs hp'.le]

end

end KPZ.SlabGraph
