module

public import KPZ.Response.NestWeight

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Annulus Truncation Marks

def tolerance (n : ℝ≥0) := (n:ℝ)^(-12:ℝ)

structure CoversFailure (N n : ℝ≥0) (E : Set Sample) (F : Set Input) : Prop where
  measurable : MeasurableSet E
  absolute : MeasurableSet F
  error : ∀ c : Center, c.2 ∈ Set.Ioc (0:ℝ) N →
    law.real (sectionAt E c \ F) ≤ (if c.1 ∈ sites n then tolerance n else 0)^2

variable {e : Experiment} {N n : ℝ≥0} {E : Set Sample} {F : Set Input}
    {d B ε J : ℝ}

theorem residual_bound (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ) ≤ (n:ℝ)^2) (hB : 0 < B) :
    ((sites n).card:ℝ) * (B * (n:ℝ)^4 * tolerance n) * N ≤
      3*B*(n:ℝ)^(-2:ℝ) := by
  have hn' : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hc : ((sites n).card:ℝ) ≤ 3*(n:ℝ)^4 := by
    rw [sites,window_card]
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^4),one_le_pow₀ hn (n := 4)]
  unfold tolerance
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) hN
    N.coe_nonneg (by positivity)).trans_eq ?_
  rw [show (-12:ℝ) = -(↑(12:ℕ):ℝ) by norm_num,show (-2:ℝ) = -(↑(2:ℕ):ℝ) by norm_num,
    rpow_neg hn'.le,rpow_neg hn'.le,rpow_natCast,rpow_natCast]
  field_simp

theorem weighted_real (h : CoversFailure N n E F)
    (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ) ≤ (n:ℝ)^2) (hB : 0 < B)
    (hW : ∀ a ∈ Set.Ioc (0:ℝ) N, ∀ z : ℤ,
      NormBound (cutsLaw N a) (weightBound z) 2 (B*(n:ℝ)^4))
    (hm : (∫⁻ y, totalWeight e N y ^ 2 ∂law) ≤ ENNReal.ofReal ((n:ℝ)^ε) ^ 2) :
    (mass e N).real E ≤ (n:ℝ)^ε * (law.real F)^(1/2:ℝ) + 3*B*(n:ℝ)^(-2:ℝ) := by
  have hd : 0 ≤ tolerance n := by unfold tolerance; positivity
  have h₁ := weighted e h.measurable h.absolute hd h.error hW
  have h₂ := h₁.trans (add_le_add (weighted_event hm F) le_rfl)
  have hf : law F ≠ ⊤ := measure_ne_top _ _
  have hf' := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hf
  have h₃ := ENNReal.toReal_mono (by finiteness) h₂
  rw [Measure.real_def,Measure.real_def,ENNReal.toReal_rpow]
  apply h₃.trans
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (n:ℝ)^ε),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ B*(n:ℝ)^4*tolerance n),
    ENNReal.toReal_natCast]
  exact add_le_add le_rfl (residual_bound hn hN hB)

theorem transfer (hJ : 0 < J) (hε : 0 < ε) :
    ∃ d H : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < H ∧
    ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, n ≤ N → N ≤ n^2 →
    ∀ e : Experiment, ∀ gap : ℝ, e.Admissible ⌊(n:ℝ)^2⌋₊ gap → 0 < gap →
    ∀ {E F}, CoversFailure N n E F → law.real F ≤ J*(n:ℝ)^(-ε) →
      (mass e N).real E ≤ H*(n:ℝ)^(-2*d) := by
  obtain ⟨B,hB,hW⟩ := weight_norm
  let d := min 1 (ε/8)
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd' : d ≤ 1 := min_le_left _ _
  refine ⟨d,J^(1/2:ℝ)+3*B,hd,hd',by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,encounter_mass (by positivity : 0 < ε/4)]
    with n hn hm N hnN hN e gap he hg E F h hf
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hN' : (N:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hN
  have hW' (a) (ha : a ∈ Set.Ioc (0:ℝ) N) (z : ℤ) :
      NormBound (cutsLaw N a) (weightBound z) 2 (B*(n:ℝ)^4) := by
    apply hW n hn' _ _ _ z
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr ha.2)]
    exact (sub_le_self _ ha.1.le).trans hN'
  apply (weighted_real h hn' hN' hB hW' (hm N hnN hN' e gap hg he)).trans
  rw [add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hn' (by linarith only [hd'])) (by positivity))
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow measureReal_nonneg hf
    (by norm_num : (0:ℝ) ≤ 1/2)) (by positivity : 0 ≤ (n:ℝ)^(ε/4))).trans
  rw [mul_rpow hJ.le (by positivity),← rpow_mul hn₀.le,mul_left_comm,← rpow_add hn₀]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn'
    (by linarith only [show d ≤ ε/8 from min_le_right _ _])) (by positivity)

end Nest

end Coordinates

end Response

end
end KPZ
