module

public import KPZ.Response.PriceSum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {X Y Z : Ω → ℝ} {U V W : Ω' → ℝ} {ε : ℝ}

theorem PricesClose.swap_last (h : PricesClose μ X Y Z ν U V W ε) :
    PricesClose μ X Z Y ν U W V ε := by
  refine ⟨⟨h.left.1,h.left.2.2,h.left.2.1⟩,⟨h.right.1,h.right.2.2,h.right.2.1⟩,?_⟩
  intro a b c
  have he (x y z : ℝ) : offer x y z = offer x z y := by unfold offer; rw [max_comm y]
  simp only [priceTest,he (_-a) (_-b) (_-c)]
  exact h.close a c b

theorem PricesClose.rotate (h : PricesClose μ X Y Z ν U V W ε) :
    PricesClose μ Y Z X ν V W U ε := by
  refine ⟨⟨h.left.2.1,h.left.2.2,h.left.1⟩,⟨h.right.2.1,h.right.2.2,h.right.1⟩,?_⟩
  intro a b c
  have he (x y z : ℝ) : offer x y z = offer z x y := by
    unfold offer
    rw [← max_assoc x y z,max_comm _ z]
  simp only [priceTest,he (_-a) (_-b) (_-c)]
  exact h.close c a b

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem offer_drop (x y : ℝ) {z : ℝ} (hz : z ≤ 0) : offer x y z = offer x y 0 := by
  have he (w : ℝ) : offer x y w = max (max 0 w) (max x y) := by
    unfold offer
    ac_rfl
  rw [he,he,max_eq_left hz,max_self]

private theorem priceTest_limit (hX : Integrable X μ) (hY : Integrable Y μ) (hZ : Integrable Z μ)
    (a b : ℝ) :
    Tendsto (fun n : ℕ => priceTest μ X Y Z a b n) atTop (𝓝 (priceTest μ X Y 0 a b 0)) := by
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (offer_integrable hX hY hZ a b n).aestronglyMeasurable) (offer_integrable hX hY hZ a b 0)
  · intro n
    refine Eventually.of_forall fun ω => ?_
    unfold offer
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl
      (sub_le_sub_left (Nat.cast_nonneg _) _)))
  · refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Z ω)] with n hn
    simp only [Pi.zero_apply,sub_zero,offer_drop _ _ (sub_nonpos.mpr hn)]

private theorem PricesClose.drop (h : PricesClose μ X Y Z ν U V W ε) (a b : ℝ) :
    |priceTest μ X Y 0 a b 0 - priceTest ν U V 0 a b 0| ≤ ε :=
  le_of_tendsto ((priceTest_limit h.left.1 h.left.2.1 h.left.2.2 a b).sub
    (priceTest_limit h.right.1 h.right.2.1 h.right.2.2 a b)).abs
      (Eventually.of_forall fun n => h.close a b n)

private theorem priceTest_zero (hX : Integrable X μ) (hY : Integrable Y μ) (a b c : ℝ) :
    priceTest μ X Y 0 a b c = max 0 (-c) +
      priceTest μ X Y 0 (a + max 0 (-c)) (b + max 0 (-c)) 0 := by
  let d := max 0 (-c)
  have he (x y : ℝ) :
      offer (x-a) (y-b) (-c) = d + offer (x-(a+d)) (y-(b+d)) 0 := by
    unfold offer
    simp only [add_max,add_zero,show d+(x-(a+d)) = x-a by ring,
      show d+(y-(b+d)) = y-b by ring]
    rw [max_comm (y-b) d,max_left_comm (x-a) d,← max_assoc d d,max_self]
    unfold d
    ac_rfl
  unfold priceTest
  simp only [Pi.zero_apply,zero_sub,neg_zero,he]
  rw [integral_add (integrable_const d)
    (by simpa only [Pi.zero_apply,sub_zero] using
      offer_integrable hX hY (integrable_const 0) (a+d) (b+d) 0),
    integral_const,probReal_univ,one_smul]

theorem PricesClose.erase (h : PricesClose μ X Y Z ν U V W ε) :
    PricesClose μ X Y 0 ν U V 0 ε := by
  refine ⟨⟨h.left.1,h.left.2.1,integrable_const 0⟩,⟨h.right.1,h.right.2.1,integrable_const 0⟩,?_⟩
  intro a b c
  rw [priceTest_zero h.left.1 h.left.2.1,priceTest_zero h.right.1 h.right.2.1,
    add_sub_add_left_eq_sub]
  exact h.drop _ _

theorem PricesClose.repeat_last (h : PricesClose μ X Y Z ν U V W ε) :
    PricesClose μ X Y Y ν U V V ε := by
  refine ⟨⟨h.left.1,h.left.2.1,h.left.2.1⟩,⟨h.right.1,h.right.2.1,h.right.2.1⟩,?_⟩
  intro a b c
  have he (x y : ℝ) : offer x (y-b) (y-c) = offer x (y-min b c) 0 := by
    unfold offer
    rw [max_sub_sub_left]
    have hf (z : ℝ) : max 0 (max x (max z 0)) = max (max 0 0) (max x z) := by ac_rfl
    rw [hf,max_self]
  simp only [priceTest,he]
  simpa only [priceTest,Pi.zero_apply,sub_zero] using h.drop a (min b c)

theorem residual_zero {H : ℝ} (hH : 0 ≤ H) : residual H 0 = H := by
  rw [residual,clipped_of_le (by simpa using hH),sub_zero]

theorem PricesClose.residual_pair (h : PricesClose μ X Y Z ν U V W ε)
    {H : ℝ} (hH : 0 < H) :
    |(∫ ω, residual H (X ω) * residual H (Y ω) ∂μ) -
      ∫ ω, residual H (U ω) * residual H (V ω) ∂ν| ≤ 24*H*ε := by
  have hh := h.erase.residual_triple hH.le
  simp only [Pi.zero_apply,residual_zero hH.le,integral_mul_const,← sub_mul,abs_mul,abs_of_pos hH] at hh
  apply le_of_mul_le_mul_right _ hH
  exact hh.trans_eq (by ring)

theorem PricesClose.residual_one (h : PricesClose μ X Y Z ν U V W ε)
    {H : ℝ} (hH : 0 < H) :
    |(∫ ω, residual H (X ω) ∂μ) - ∫ ω, residual H (U ω) ∂ν| ≤ 24*ε := by
  have hh := h.erase.swap_last.residual_pair hH
  simp only [Pi.zero_apply,residual_zero hH.le,integral_mul_const,← sub_mul,abs_mul,abs_of_pos hH] at hh
  apply le_of_mul_le_mul_right _ hH
  exact hh.trans_eq (by ring)

end Response

end
end KPZ
