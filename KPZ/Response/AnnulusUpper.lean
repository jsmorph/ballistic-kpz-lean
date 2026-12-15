module

public import KPZ.Response.AnnulusLower

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open Band

variable {g : Ratio} {r : ℝ≥0} {x i j : ℤ} {C p B D Y t : ℝ} {S : Set ℝ} {y : Input}
    {Z : Zone}

def Zone.Upper (Z : Zone) (r : ℝ≥0) (B D : ℝ) (y : Input) :=
  ∀ ⦃a b⦄, Z.Span a b → (r:ℝ) ≤ b-a → ∀ ⦃i j⦄,
    distanceAt r Z.c i ≤ B → distanceAt r Z.c j ≤ B →
    passageScore i j (read y a b) ≠ ⊥ ∧ Q0 (duration a b) i j (read y a b) ≤ D*beta Z.n

private theorem near_bill (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℝ≥0 in atTop,
      ∀ ⦃i j x : ℤ⦄, distanceAt r x i ≤ B → distanceAt r x j ≤ B →
        ∀ ⦃s : ℝ⦄, (r:ℝ) ≤ s → |(j:ℝ)-i| ≤ 1/2*s ∧ bill (1/2) s ((j:ℝ)-i) ≤ D*beta r := by
  obtain ⟨D,P,δ,hD,_,hδ,h⟩ := poly_shape Range.estimates.window angular_contraction hB
    (by norm_num : (0:ℝ) ≤ 0)
  refine ⟨D,hD,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with r hh hr i j x hi hj s hs
  have hr' := zero_lt_one.trans_le hr
  have ht := NNReal.coe_pos.mpr hr'
  have h₁ := (div_le_iff₀ (spatialWidth_pos hr')).mp hi
  have h₂ := (div_le_iff₀ (spatialWidth_pos hr')).mp hj
  specialize hh 1 le_rfl (one_le_rpow (by exact_mod_cast hr) hδ.le)
  simp only [one_rpow,mul_one] at hh
  have h₃ := abs_sub_le (j:ℝ) x i
  rw [abs_sub_comm (x:ℝ) i] at h₃
  have h₄ : |(j:ℝ)-i| ≤ 1/2*r := by linarith only [h₁,h₂,h₃,hh.1]
  refine ⟨by linarith only [h₄,hs],(cone_half.bill_decreasing ht hs _).trans ?_⟩
  rw [bill_inside (by rwa [abs_div,abs_of_pos ht,div_le_iff₀ ht])]
  have hv := hh.2 (i-x) (j-x) (by simpa using h₁) (by simpa using h₂)
  simpa [shapeCost] using hv

theorem Ratio.near_upper (g : Ratio) (p : ℝ) (hC : 1 ≤ C) (hY : 1 ≤ Y) (hB : 1 ≤ B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ {S : Set ℝ} {t : ℝ} {x : ℤ} {y : Input},
      (g.zone S r t x).Control g.ε C p Y y → (g.zone S r t x).Upper r B D y := by
  obtain ⟨D,hD,hd⟩ := near_bill hB
  have hc := zero_lt_one.trans_le hC
  have hB' := zero_le_one.trans hB
  have hr := zero_lt_one.trans_le (g.price_ge hY hB')
  let A := C*(g.price Y B)^p
  have hA : 0 ≤ A := by unfold A; positivity
  have hl : Tendsto (fun r : ℝ≥0 => (r:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine ⟨1+2*D+A,by linarith,?_⟩
  filter_upwards [hd,eventually_ge_atTop 1,hl.eventually_ge_atTop (C*g.price Y B)]
    with r h hr₀ hl₀ S t x y hy a b hs ht i j hi hj
  have hr' := zero_lt_one.trans_le hr₀
  have hh := g.estimate hr₀ hY hc.le hy hs ht
    (j := j) (.inl ((distanceAt_mono hr' (g.total r) x i).trans hi))
  have hs' : (r:ℝ) ≤ duration a b := by rwa [span hs.time.le]
  obtain ⟨hu,hv⟩ := h hi hj hs'
  refine ⟨hh.truePath hu (hl₀.trans hs'),(hh.upper hu).trans ?_⟩
  have h₁ := hv.trans (mul_le_mul_of_nonneg_left (beta_mono hr' (g.total r)) hD.le)
  have h₂ := mul_le_mul_of_nonneg_right (show 1+g.ε ≤ 2 by linarith only [g.step.small])
    (cone_half.bill_nonneg (duration a b).coe_nonneg ((j:ℝ)-i))
  simp only [Ratio.zone] at h₁ h₂ ⊢
  unfold A
  linarith only [h₁,h₂,beta_pos (g.K*(g.K*r))]

end Annulus

end Coordinates

end Response

end
end KPZ
