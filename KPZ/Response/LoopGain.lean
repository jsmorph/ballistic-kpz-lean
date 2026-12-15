module

public import KPZ.Response.LocalForcing
public import KPZ.Response.BetaUpperGrowth
public import KPZ.Response.ScaleGain
public import KPZ.Centered.Theorem

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Fields Ramp

namespace Force

variable {t : ℝ≥0} {p H U C : ℝ} {z : ℤ} {r : ℕ} {B : Box}

theorem forcing_sublist {s s' : History} (h : s ∈ forcing z r H) (hs : s.Sublist s')
    (hu : U ≤ H) : s' ∈ forcing z r U := by
  intro x hx y hy
  obtain ⟨v,hv,he,hh⟩ := h x hx y hy
  obtain ⟨u,h₁,h₂,h₃,_⟩ := hv.insert hs
  exact ⟨u,h₁,h₂.trans he,hu.trans (hh.trans (Nat.cast_le.mpr h₃))⟩

theorem forcing_append {s s' : History} (h : s ∈ forcing z r H) (h' : s' ∈ forcing z r U) :
    s ++ s' ∈ forcing z r (H+U) := by
  intro x hx y hy
  have hz : z ∈ window z r := by simp
  obtain ⟨v,hv,hv',hh⟩ := h x hx z hz
  obtain ⟨u,hu,he,hh'⟩ := h' z hz y hy
  rw [← hv'] at hu he
  exact ⟨v++u,hv.append hu,(endpoint_append _ _ _).trans he,
    by rw [score_append,Nat.cast_add]; exact add_le_add hh hh'⟩

theorem forcing_repeat (hp : 0 ≤ p)
    (h : p ≤ (historyLaw B t).real (forcing z 0 H)) (k : ℕ) :
    p^k ≤ (historyLaw B (k*t)).real (forcing z 0 (k*H)) := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_zero,Nat.cast_zero,zero_mul,zero_mul,← probReal_univ (μ := historyLaw B 0)]
    refine measureReal_mono ?_
    intro s _ x hx y hy
    have he : x = y := by rw [mem_window] at hx hy; omega
    obtain ⟨w,hw,hw',_⟩ := Leg.wait s x
    exact ⟨w,hw,hw'.trans he,by simp⟩
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    refine (mul_le_mul ih h hp measureReal_nonneg).trans ?_
    rw [← measureReal_prod_prod,← (append_historyLaw B (k*t) t).measureReal_preimage
      MeasurableSet.of_discrete.nullMeasurableSet]
    exact measureReal_mono fun _ h => forcing_append h.1 h.2

variable {γ : ℝ}

private theorem scale_for_repetition (hC : 0 < C) (hH : 1 ≤ H) (hγ : 0 < γ) {k : ℕ}
    (hk : (4*C*H)^γ⁻¹ ≤ (k:ℝ)) (ht : (4*(k:ℝ))^γ * beta (4*t) ≤ C * (4*k) * beta (t/k)) :
    H*beta (4*t) ≤ k*beta (t/k) := by
  have hH' := zero_lt_one.trans_le hH
  have h : 4*C*H ≤ (4*(k:ℝ))^γ := by
    have hh := rpow_le_rpow (by positivity) (hk.trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4))) hγ.le
    rwa [← rpow_mul (by positivity : (0:ℝ) ≤ 4*C*H),inv_mul_cancel₀ hγ.ne',rpow_one] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*C)
  linarith only [(mul_le_mul_of_nonneg_right h (beta_pos _).le).trans ht]

private theorem repeat_bound (hp : 0 < p) (hH : 1 ≤ H) (hC : 0 < C) (hγ : 0 < γ) :
    exp (-((1+|log p|)*((4*C)^γ⁻¹+1)*H^γ⁻¹)) ≤ p^⌈(4*C*H)^γ⁻¹⌉₊ := by
  have hH' := zero_lt_one.trans_le hH
  let k := ⌈(4*C*H)^γ⁻¹⌉₊
  have hk : (k:ℝ) ≤ ((4*C)^γ⁻¹+1)*H^γ⁻¹ := by
    refine (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (4*C*H)^γ⁻¹)).le.trans ?_
    rw [mul_rpow (by positivity) (by positivity),add_mul,one_mul]
    exact add_le_add le_rfl (one_le_rpow hH (by positivity))
  have h := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 1 + |log p|)
  have h' := mul_le_mul_of_nonneg_left (neg_le_abs (log p)) (Nat.cast_nonneg (α := ℝ) k)
  rw [← exp_log hp,← exp_nat_mul,log_exp]
  exact exp_monotone (by change _ ≤ (k:ℝ)*log p; linarith only [h,h',Nat.cast_nonneg (α := ℝ) k])

def LoopProbability (q : ℝ) : Prop :=
  ∃ D L : ℝ, 0 < D ∧ 0 < L ∧ ∀ H : ℝ, 1 ≤ H →
    ∀ᶠ t : ℝ≥0 in atTop, ∀ R : ℕ, D*spatialWidth t ≤ R → ∀ z : ℤ,
      exp (-(L*H^q)) ≤ (historyLaw (window z R) t).real
        (forcing z 0 (speed*t + H*beta (4*t)))

private theorem loops (hC : 0 < C) (hγ : 0 < γ)
    (hb : ∀ᶠ s : ℝ≥0 in atTop, ∀ t : ℝ≥0, s ≤ t →
      ((t:ℝ)/s)^γ * beta t ≤ C*((t:ℝ)/s)*beta s) : LoopProbability γ⁻¹ := by
  have hk := local_of_growth angular_contraction Centered.tail beta_growth (by norm_num : (0.99:ℝ) < 1)
  obtain ⟨p,D,hp,hD,he⟩ := local_gain angular_contraction beta_growth hk (D := 1) (H := 1)
    one_pos one_pos
  refine ⟨D,(1+|log p|)*((4*C)^γ⁻¹+1),hD,by positivity,fun H hH => ?_⟩
  let k := ⌈(4*C*H)^γ⁻¹⌉₊
  have hH' := zero_lt_one.trans_le hH
  have hk : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hk' : (1:ℝ≥0) ≤ k := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk'
  have ht : Tendsto (fun t : ℝ≥0 => t/k) atTop atTop := tendsto_id.atTop_div_const hk₀
  filter_upwards [ht.eventually he,ht.eventually (eventually_ge_atTop 1),
    ht.eventually hb] with t he h₁ hb R hR z
  have h₂ : 0 < t/k := zero_lt_one.trans_le h₁
  have h₃ : t/k ≤ t := div_le_self (by positivity) hk'
  have heq : (k:ℝ≥0) * (t/k) = t := mul_div_cancel₀ _ hk₀.ne'
  have hw := spatialWidth_mono h₂ h₃
  have hy := he 0 R (by simpa using (spatialWidth_pos h₂).le)
    ((mul_le_mul_of_nonneg_left hw hD.le).trans hR) z
  have hb' := hb (4*t) (h₃.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have hr : ((4*t:ℝ≥0):ℝ)/(t/k:ℝ≥0) = 4*(k:ℝ) := by
    rw [div_eq_iff (NNReal.coe_pos.mpr h₂).ne',mul_assoc,← NNReal.coe_natCast,
      ← NNReal.coe_mul,heq]
    norm_num
  rw [hr] at hb'
  have hg' := scale_for_repetition hC hH hγ (Nat.le_ceil _) hb'
  have hr' := forcing_repeat hp.le hy k
  rw [heq] at hr'
  refine (repeat_bound hp hH hC hγ).trans (hr'.trans (measureReal_mono ?_))
  intro s hs
  apply forcing_sublist hs (List.Sublist.refl _)
  have hq : (k:ℝ) * (t/k:ℝ≥0) = t := by exact_mod_cast heq
  linarith only [hg',congrArg (fun x => speed*x) hq]

/-- The middle-quarter crossing in §30 has a stretched exponential
lower bound uniform in the choice of required gain. -/
theorem loop_probability : ∃ q : ℝ, 0 < q ∧ LoopProbability q := by
  obtain ⟨γ,hγ,_,h⟩ := Diameter.scale_gain angular_contraction
  exact ⟨γ⁻¹,by positivity,loops (by norm_num : (0:ℝ) < 4) hγ
    (h.mono fun _ h t ht => (h t ht).2)⟩

theorem loop_probability_two (hu : BetaUpperGrowth) : LoopProbability 2 := by
  obtain ⟨C,ε,hC,hε,hb⟩ := hu
  rw [show (2:ℝ) = (1/2:ℝ)⁻¹ by norm_num]
  apply loops hC (by norm_num)
  filter_upwards [eventually_ge_atTop 1] with s hs t ht
  have h₁ : (1:ℝ) ≤ (t:ℝ)/s := (one_le_div (NNReal.coe_pos.mpr (zero_lt_one.trans_le hs))).mpr ht
  have hx := zero_lt_one.trans_le h₁
  have h := (hb s t hs ht).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le h₁ (by linarith only [hε] : 1/2-ε ≤ 1/2)) hC.le)
  rw [div_le_iff₀ (beta_pos _)] at h
  refine (mul_le_mul_of_nonneg_left h (rpow_nonneg hx.le (1/2))).trans_eq ?_
  rw [← mul_assoc,mul_left_comm,← rpow_add hx,show (1/2:ℝ)+1/2 = 1 by norm_num,rpow_one]

end Force

end Response

end
end KPZ
