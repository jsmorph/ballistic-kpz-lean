module

public import KPZ.OnePoint.Units
public import KPZ.EndpointMoments.Grid

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields PressureBlocks Barrier
noncomputable section

variable {n : ℕ} {t : ℝ≥0} {r a b A R u : ℝ} {x y : ℤ}

def widthAt (r a : ℝ) := r * width (a/r)

structure Scale (A r a : ℝ) : Prop where
  base : 1 ≤ r
  lower : r^(45/100:ℝ) ≤ a
  upper : a ≤ A*√r

theorem Scale.one (h : Scale A r a) : 1 ≤ a :=
  (one_le_rpow h.base (by norm_num : (0:ℝ) ≤ 45/100)).trans h.lower

theorem Scale.pos (h : Scale A r a) : 0 < a := zero_lt_one.trans_le h.one

theorem Scale.width_pos (h : Scale A r a) : 0 < widthAt r a := by
  have hr := zero_lt_one.trans_le h.base
  exact mul_pos hr (KPZ.width_pos (div_pos h.pos hr))

theorem Scale.width_le (h : Scale A r a) : widthAt r a ≤ r := by
  have hr := zero_lt_one.trans_le h.base
  exact mul_le_of_le_one_right hr.le (width_mem (div_pos h.pos hr).le).2

structure Profile (A : ℝ) (f : ℝ≥0 → ℝ) (s : ℝ≥0) : Prop where
  initial : f 1 = A
  positive : ∀ r : ℝ≥0, 1 ≤ r → r ≤ s → 0 < f r
  growth : ∀ r l : ℝ≥0, 1 ≤ r → r ≤ l → l ≤ s →
    ((r:ℝ)/l)^(1/2:ℝ) ≤ f r / f l ∧ f r / f l ≤ ((r:ℝ)/l)^(45/100:ℝ)

theorem Profile.scale {f : ℝ≥0 → ℝ} {s : ℝ≥0} (h : Profile A f s) (hA : 1 ≤ A)
    (ht : 1 ≤ t) (hts : t ≤ s) : Scale A t (f t) := by
  obtain ⟨hu,hl⟩ := h.growth 1 t le_rfl ht hts
  have hp := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  have hf := h.positive t ht hts
  rw [h.initial,NNReal.coe_one,one_div,inv_rpow hp.le,← sqrt_eq_rpow] at hu
  rw [h.initial,NNReal.coe_one,one_div,inv_rpow hp.le] at hl
  refine ⟨by exact_mod_cast ht,?_,?_⟩
  · rw [← one_div,div_le_div_iff₀ hf (by positivity),one_mul] at hl
    exact (le_mul_of_one_le_left (by positivity) hA).trans hl
  rw [← one_div,div_le_div_iff₀ (by positivity) hf,one_mul] at hu
  exact hu

theorem beta_power {d : ℝ} (hd : 1/3 < d) (C : ℝ) :
    ∀ᶠ t : ℝ≥0 in atTop, C*beta t ≤ (t:ℝ)^d := by
  obtain ⟨_,_,_,_,c,_,_,_,_,_,_,_,_,_,_,h,_⟩ := fixed_units
  have h₁ := cubeScale_pos (show (0:ℝ≥0) < 12 by norm_num)
  have h₂ := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [eventually_gt_atTop 0,h.eventually_lt_const (show c < c+1 by linarith),
    h₂.eventually_ge_atTop (C*((c+1)/cubeScale 12))]
    with t ht hh hu
  have hp := NNReal.coe_pos.mpr ht
  have hb := beta_pos t
  have hq := cubeScale_pos ht
  by_cases hC : C ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hC hb.le).trans (by positivity)
  have h₃ : beta t / cubeScale t ≤ (c+1)/cubeScale 12 := by
    rw [le_div_iff₀' h₁,← mul_div_assoc]
    exact hh.le
  rw [show d=(d-1/3)+1/3 by ring,rpow_add hp]
  apply (div_le_iff₀ hq).mp
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left h₃ (le_of_not_ge hC)).trans hu

theorem power_margin {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ) (C : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      C*beta t*((t:ℝ)^γ)^p ≤ (t:ℝ)^(45/100:ℝ) := by
  let γ := min δ ((1/20)/p)
  have hγ : 0 < γ := by unfold γ; positivity
  have hq : γ*p ≤ 1/20 := (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨γ,hγ,min_le_left _ _,?_⟩
  filter_upwards [beta_power (d := 2/5) (by norm_num) C,eventually_ge_atTop 1] with t h ht
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((t:ℝ)^γ)^p)).trans ?_
  rw [← rpow_mul t.coe_nonneg,← rpow_add (zero_lt_one.trans_le ht')]
  exact rpow_le_rpow_of_exponent_le ht' (by linarith)

end

end KPZ.BoxBounds
