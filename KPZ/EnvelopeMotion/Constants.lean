module

public import KPZ.EnvelopeMotion.Domain

@[expose] public section

namespace KPZ.EnvelopeMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion
open RealMotion Fields.Contact

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {α f Δ K : ℝ} {T L : ℝ≥0}

def Dominates (L C D : ℝ) :=
  ∀ {x y z w : ℝ}, 1 ≤ x → 0 ≤ y → y ≤ (2*L)*x → 0 ≤ z → z ≤ (2*L)*w →
    (C+1)*y^C*z ≤ D*x^D*w

theorem dominates (hL : 1 ≤ (L:ℝ)) (hC : 1 ≤ C) :
    ∃ D : ℝ, C ≤ D ∧ Dominates L C D := by
  have h₂ : 1 ≤ 2*(L:ℝ) := by linarith
  have hp := zero_lt_one.trans_le h₂
  have hc := zero_lt_one.trans_le hC
  let D := (C+1)*(2*(L:ℝ))^C*(2*(L:ℝ))
  have hd : C ≤ D := by
    apply (le_add_of_nonneg_right zero_le_one).trans
    apply le_trans (le_mul_of_one_le_right (by positivity : 0 ≤ C+1)
      (one_le_rpow h₂ hc.le))
    exact le_mul_of_one_le_right (by positivity) h₂
  refine ⟨D,hd,?_⟩
  intro x y z w hx hy hxy hz hzw
  have hw := nonneg_of_mul_nonneg_right (hz.trans hzw) hp
  calc
    _ ≤ (C+1)*((2*L)*x)^C*((2*L)*w) := mul_le_mul
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hy hxy hc.le) (by positivity))
      hzw hz (by positivity)
    _ = D*x^C*w := by rw [mul_rpow hp.le (zero_le_one.trans hx)]; unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx hd) (hc.le.trans hd)) hw

theorem Dominates.apply (g : Dominates L C D)
    {w : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ (2*L)*x) (hz : 0 ≤ z)
    (hzw : z ≤ (2*L)*w) : C*y^C*z ≤ D*x^D*w :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (rpow_nonneg hy C)) hz).trans (g hx hy hxy hz hzw)

theorem Scales.tail (s : Scales α T L) (hr : 1 ≤ r) : 1 ≤ (L:ℝ)*r :=
  one_le_mul_of_one_le_of_one_le s.one hr

theorem Scales.shift (s : Scales α T L) (n t : ℝ≥0) (hr : 1 ≤ r) :
    bracket (L*n) t (L*r) ≤ (2*L)*bracket n t r := by
  have hL : 1 ≤ (L:ℝ) := s.one
  have hh := RealMotion.bracket_scale hL (t := L*n) (n := n) (by rw [NNReal.coe_mul]) t hr
  have hb := mul_le_mul_of_nonneg_left (bracket_ge n t r) L.coe_nonneg
  unfold bracket at hh hb ⊢
  linarith only [hh,hb,hr]

theorem Scales.scale (s : Scales α T L) (ht : 1 ≤ t) :
    beta (L*t) ≤ (2*L)*realScale α t ∧ spatialWidth (L*t) ≤ (2*L)*realSpan α t := by
  rw [mul_comm (2:ℝ),mul_assoc,mul_assoc]
  exact ⟨(s.grow ht).1.trans (mul_le_mul_of_nonneg_left (s.small t ht) L.coe_nonneg),
    (s.grow ht).2.trans (mul_le_mul_of_nonneg_left (s.short t ht) L.coe_nonneg)⟩

end
end KPZ.EnvelopeMotion
