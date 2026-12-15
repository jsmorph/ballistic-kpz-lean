module

public import KPZ.Offers.Cut

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

variable {J : Prizes} {s : ℝ≥0} {δ γ U α σ η ε b X c : ℝ}

theorem grow (h : α < δ) (hD : 0 < D) (C : ℝ) :
    ∀ᶠ U : ℝ in atTop, C*U^α ≤ D*U^δ := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop (C/D),
    eventually_gt_atTop 0] with U hh hu
  rw [rpow_sub hu,div_le_div_iff₀ hD (by positivity)] at hh
  exact hh.trans_eq (mul_comm _ _)

theorem absorbs (h : α < δ) (C : ℝ) : ∀ᶠ U : ℝ in atTop, C*U^α ≤ U^δ := by
  simpa using grow h one_pos C

theorem dominates (h : 0 < σ) (b : ℝ) : ∃ m : ℕ, 1 ≤ m ∧
    ∀ U : ℝ, 1 ≤ U → U ≤ (U^σ)^m ∧ U^b ≤ (U^σ)^m := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max 1 (max 1 b/σ))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  rw [div_le_iff₀' h] at h₂
  refine ⟨m,by exact_mod_cast h₁,fun U hu => ?_⟩
  rw [← rpow_mul_natCast (zero_le_one.trans hu)]
  exact ⟨(rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hu ((le_max_left _ _).trans h₂)),
    rpow_le_rpow_of_exponent_le hu ((le_max_right _ _).trans h₂)⟩

theorem width_ratio (hs : 0 < s) (ht : s ≤ t) :
    spatialWidth t ≤ ((t:ℝ)/s)*spatialWidth s := by
  have hh := (spatialWidth_ratio hs ht).1
  rw [div_le_div_iff₀ (NNReal.coe_pos.mpr (hs.trans_le ht)) (spatialWidth_pos (hs.trans_le ht))] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (NNReal.coe_pos.mpr hs)]
  linarith only [hh]

theorem width_order (hs : 1 ≤ s) (ht : s ≤ t)
    (hg : ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t → c*((t:ℝ)/s)^η ≤ beta t/beta s) :
    c*((t:ℝ)/s)^η * spatialWidth s ≤ spatialWidth t := by
  have h₁ := hg s t hs ht
  have h₂ := (spatialWidth_ratio (zero_lt_one.trans_le hs) ht).2
  rw [le_div_iff₀ (beta_pos s)] at h₁
  rw [div_le_div_iff₀ (spatialWidth_pos (zero_lt_one.trans_le (hs.trans ht))) (beta_pos t)] at h₂
  apply le_of_mul_le_mul_left _ (beta_pos s)
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (spatialWidth_pos (zero_lt_one.trans_le hs)).le]

theorem powers (hU : 1 ≤ U) (hα : 0 < α) (hσ : 0 < σ) (hγ : 0 < γ)
    (hσγ : 8*σ ≤ α*γ) (hs : 1 ≤ s) (hr : 140*U^(σ+2*α) ≤ U^δ) :
    ∃ n : ℕ, 0 < n ∧ (U^σ)^8 ≤ (n:ℝ)^γ ∧
      ∃ t S : ℝ≥0, S = n*t ∧ s ≤ t ∧ (t:ℝ) = U^α*s ∧ (S:ℝ) ≤ U^δ*s ∧
        (↑(7*Diameter.span (U^σ) S:ℕ):ℝ) ≤ U^δ*spatialWidth s := by
  let n := ⌈U^α⌉₊
  have hU₀ := zero_lt_one.trans_le hU
  have hn₀ := one_le_rpow hU hα.le
  have hn : 0 < n := Nat.ceil_pos.mpr (zero_lt_one.trans_le hn₀)
  have hn' : (n:ℝ) ≤ 2*U^α := (Nat.ceil_lt_add_one (zero_le_one.trans hn₀)).le.trans
    (by linarith)
  have hσ' := one_le_rpow hU hσ.le
  let t : ℝ≥0 := ⟨U^α*s,by positivity⟩
  have ht : s ≤ t := le_mul_of_one_le_left s.coe_nonneg hn₀
  have ht' : (t:ℝ) = U^α*s := rfl
  let S := n*t
  have hS : t ≤ S := le_mul_of_one_le_left t.coe_nonneg (by exact_mod_cast hn)
  have h₁ : (U^σ)^8 ≤ (n:ℝ)^γ := by
    rw [← rpow_mul_natCast hU₀.le]
    apply (rpow_le_rpow_of_exponent_le hU (show σ*(8:ℕ) ≤ α*γ by
      norm_num; linarith only [hσγ])).trans
    rw [rpow_mul hU₀.le]
    exact rpow_le_rpow (by positivity) (Nat.le_ceil _) hγ.le
  have h₂ : (S:ℝ) ≤ 2*U^(2*α)*s := by
    rw [two_mul α,rpow_add hU₀,show (S:ℝ) = (n:ℝ)*t by simp [S],ht']
    exact (mul_le_mul_of_nonneg_right hn' (by positivity)).trans_eq (by ring)
  rw [rpow_add hU₀] at hr
  have h₃ : 2*U^(2*α) ≤ U^δ := by
    linarith only [hr,mul_le_mul_of_nonneg_right hσ' (show 0 ≤ U^(2*α) by positivity),
      show 0 ≤ U^(2*α) by positivity]
  refine ⟨n,hn,h₁,t,S,rfl,ht,ht',h₂.trans (mul_le_mul_of_nonneg_right h₃ s.coe_nonneg),?_⟩
  have hw := width_ratio (zero_lt_one.trans_le hs) (ht.trans hS)
  have hu := (div_le_iff₀ (NNReal.coe_pos.mpr (zero_lt_one.trans_le hs))).mpr h₂
  have hp := (spatialWidth_pos (zero_lt_one.trans_le hs)).le
  have hv := hw.trans (mul_le_mul_of_nonneg_right hu hp)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_left (Diameter.span_size ((hs.trans ht).trans hS) hσ')
    (show (0:ℝ) ≤ 7 by norm_num)).trans
  linarith only [mul_le_mul_of_nonneg_right hr hp,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ U^σ by positivity)]

end
end KPZ.Offers
