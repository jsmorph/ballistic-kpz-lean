module

public import KPZ.Avoidance.Iterate

@[expose] public section

namespace KPZ.Avoidance

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Comparison.Shape Intervals Comparison.Endpoint Fields

variable {m u q : ℝ} {t : ℝ≥0}

def Timely (x y : ℤ) (t : ℝ≥0) (u : ℝ) (ω : Slice) :=
  ∀ k : ℕ, passageScore x y ω = ↑k → shape ((y:ℝ)-x) k ≤ t+u

theorem timely_zero (x : ℤ) (t : ℝ≥0) (hu : 0 < u) :
    Except (clocks t) (exp (-(u^2)/(4*(t+2*u)))) (Timely 0 x t u) := by
  by_cases h : ∃ k : ℕ, (t:ℝ) + u < shape x k
  · let k := Nat.find h
    have hl : (t:ℝ) + u < shape x k := Nat.find_spec h
    apply le_trans _ (point_early t x k hu (by linarith only [hl,(mean_shape x k).1]))
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    by_contra he
    apply hω
    intro l hh
    rw [Int.cast_zero,sub_zero]
    by_contra! hn
    exact he (score_at_origin.mp (fromSite_mono (show k ≤ l from Nat.find_min' h hn)
      (passageScore_eq.mp hh).1))
  have ha : ∀ᵐ ω ∂clocks t, Timely 0 x t u ω := Eventually.of_forall fun _ k _ => by
    rw [Int.cast_zero,sub_zero]; exact not_lt.mp fun hk => h ⟨k,hk⟩
  exact (Except.of_ae ha).mono (exp_pos _).le

theorem timely (x y : ℤ) (t : ℝ≥0) (hu : 0 < u) :
    Except (clocks t) (exp (-(u^2)/(4*(t+2*u)))) (Timely x y t u) := by
  apply ((timely_zero (y-x) t hu).pull (relabel_clocks (Equiv.addRight x) t)).imp
  intro ω h k hk
  specialize h k
  rw [score_shift,zero_add,sub_add_cancel,Int.cast_zero,sub_zero,Int.cast_sub] at h
  exact h hk

def rate (m : ℝ) := exp (-(m^(1/20:ℝ))/12)

theorem rate_pos (m : ℝ) : 0 < rate m := exp_pos _

theorem early_exponent (hm : 1 ≤ m) (ht : (t:ℝ) ≤ m) :
    exp (-((m^(3/5:ℝ))^2)/(4*(t+2*m^(3/5:ℝ)))) ≤ rate m := by
  have hm' := zero_lt_one.trans_le hm
  have h₁ : m^(3/5:ℝ) ≤ m := by
    simpa using rpow_le_rpow_of_exponent_le hm (by norm_num : (3/5:ℝ) ≤ 1)
  rw [rate,exp_le_exp,neg_div,neg_div,neg_le_neg_iff,div_le_div_iff₀ (by norm_num)
    (by positivity)]
  have he : m^(1/20:ℝ)*m ≤ (m^(3/5:ℝ))^2 := by
    rw [← rpow_add_one hm'.ne',← rpow_mul_natCast hm'.le]
    exact rpow_le_rpow_of_exponent_le hm (by norm_num)
  linarith only [he,mul_le_mul_of_nonneg_left (by linarith : (t:ℝ)+2*m^(3/5:ℝ) ≤ 3*m)
    (rpow_nonneg hm'.le (1/20:ℝ))]

theorem rate_mono {n : ℝ} (hm : 0 ≤ m) (hn : m ≤ n) : rate n ≤ rate m := by
  unfold rate
  exact exp_monotone (div_le_div_of_nonneg_right
    (neg_le_neg (rpow_le_rpow hm hn (by norm_num))) (by norm_num))

structure Pair (q m : ℝ) (x y : ℤ) (t : ℝ≥0) (ω : Slice) : Prop where
  quick : Timely x y t ((max m (t:ℝ))^(3/5:ℝ)) ω
  inside : m ≤ t → |((y:ℝ)-x)/t| ≤ q → AccuratePair t x y ((t:ℝ)^(3/5:ℝ)) ω

theorem inside_pair (hq : q < 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x y : ℤ,
      Except (clocks t) (6*rate t) fun ω =>
        |((y:ℝ)-x)/t| ≤ q → AccuratePair t x y ((t:ℝ)^(3/5:ℝ)) ω := by
  filter_upwards [cone_accuracy (le_refl (0:ℝ)) hq (show 0 < (1:ℝ) by norm_num)
      (show (1/20:ℝ) + 1/2 < 3/5 by norm_num) (by norm_num),
      eventually_ge_atTop 1] with t ht ht' x y
  let u := (t:ℝ)^(1/20:ℝ)
  have hu : 1 ≤ u := one_le_rpow (by exact_mod_cast ht') (by norm_num)
  have h : Except (clocks t) (6*rate t) (ConeAccurate t 0 q ((t:ℝ)^(3/5:ℝ))) := by
    specialize ht u hu le_rfl
    rw [one_mul,mul_zero,zero_add,mul_one] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (exp_monotone
      (show -u ≤ -u/12 by linarith)) (by norm_num))
  apply (h.pull (relabel_clocks (Equiv.addRight x) t)).imp
  intro ω hω hy
  obtain ⟨k,hk,he⟩ := hω 0 (y-x) (by simp) (by simpa using hy)
  rw [score_shift,zero_add,sub_add_cancel] at hk
  exact ⟨k,hk,by simpa only [shapeCost,Int.cast_zero,sub_zero,Int.cast_sub] using he⟩

theorem pair (hq : q < 1) :
    ∀ᶠ m : ℝ in atTop, ∀ t : ℝ≥0, ∀ x y : ℤ,
      Except (clocks t) (7*rate m) (Pair q m x y t) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (inside_pair hq)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (T:ℝ)] with m hm hm' t x y
  have hm₀ := zero_lt_one.trans_le hm
  have hu := (timely x y t (show 0 < (max m (t:ℝ))^(3/5:ℝ) by positivity)).mono
    ((early_exponent (hm.trans (le_max_left _ _)) (le_max_right _ _)).trans
      (rate_mono hm₀.le (le_max_left _ _)))
  by_cases h : m ≤ t
  · have hv := (hT t (NNReal.coe_le_coe.mp (hm'.trans h)) x y).mono
      (mul_le_mul_of_nonneg_left (rate_mono hm₀.le h) (by norm_num))
    exact ((hu.and hv).imp (Q := Pair q m x y t) fun _ he =>
      ⟨he.1,fun _ => he.2⟩).mono (by linarith)
  exact (hu.imp (Q := Pair q m x y t) fun _ ha =>
    ⟨ha,fun hh => (h hh).elim⟩).mono (by linarith [rate_pos m])

end
end KPZ.Avoidance
