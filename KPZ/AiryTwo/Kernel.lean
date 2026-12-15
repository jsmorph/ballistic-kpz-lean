/-
Adapted from Scott Armstrong, KPZ-directed-landscape, Apache-2.0.
https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/KPZFixedPoint/SingleWedge/OffSite.lean
The single-wedge reduction below allows distinct observation sites.  It
conjugates the ordered heat kernel and the Airy product by the same weight.
-/
module

public import KPZ.AiryTwo.Defs
public import KPZDirectedLandscape.KPZFixedPoint.SingleWedge.OffSite
public import KPZDirectedLandscape.Fredholm.Conjugation.Diagonal
import all KPZDirectedLandscape.KPZFixedPoint.SingleWedge.OffSite
import KPZDirectedLandscape.KPZFixedPoint.AiryUnit.VerticalLine
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

public section

namespace KPZ.AiryTwo

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint MeasureTheory Set
noncomputable section

variable {m : ℕ}

private theorem single_height (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (z : ℝ) :
    mqrHeightIntegrand (singleWedge 0 0) ⟨1,zero_lt_one⟩ ξ u v z =
      (Iic (0 : ℝ)).indicator (fun z =>
        airyKernel ⟨1,zero_lt_one⟩ (-ξ u.1) z u.2 *
        airyKernel ⟨1,zero_lt_one⟩ (ξ v.1) z v.2) z := by
  by_cases hz : z ≤ 0 <;> simp [mqrHeightIntegrand,singleWedge_hit,Set.indicator,hz]

private theorem product_shift (x y u v s : ℝ) :
    airyKernel ⟨1,zero_lt_one⟩ (-x) (-s) u * airyKernel ⟨1,zero_lt_one⟩ y (-s) v =
      Real.exp (x^3/3-x*(u+x^2)) *
        (Real.exp ((y-x)*s) * Airy.airyAi (u+x^2+s) * Airy.airyAi (v+y^2+s)) *
      (Real.exp (y^3/3-y*(v+y^2)))⁻¹ := by
  rw [show airyKernel ⟨1,zero_lt_one⟩ y (-s) v =
    airyKernel ⟨1,zero_lt_one⟩ (-(-y)) (-s) v by rw [neg_neg],
    airyKernel_unit_neg_eq x,airyKernel_unit_neg_eq (-y)]
  simp only [airyKernel_unit_zero_eq_airyAi,sub_zero,sub_neg_eq_add,neg_sq]
  have he : Real.exp (-(2*x^3/3)+x*(-s-u)) * Real.exp (-(2*(-y)^3/3)+(-y)*(-s-v)) =
      Real.exp (x^3/3-x*(u+x^2)) * Real.exp ((y-x)*s) *
      (Real.exp (y^3/3-y*(v+y^2)))⁻¹ := by
    rw [← Real.exp_neg,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [mul_mul_mul_comm,he,add_right_comm u s,add_right_comm v s]
  ring

private theorem integral_shift (x y u v : ℝ) :
    (∫ z in Iic (0 : ℝ),
      airyKernel ⟨1,zero_lt_one⟩ (-x) z u * airyKernel ⟨1,zero_lt_one⟩ y z v) =
      Real.exp (x^3/3-x*(u+x^2)) *
        (∫ s in Ici (0 : ℝ), Real.exp ((y-x)*s) * Airy.airyAi (u+x^2+s) *
          Airy.airyAi (v+y^2+s)) * (Real.exp (y^3/3-y*(v+y^2)))⁻¹ := by
  have he := integral_comp_neg_Ioi 0 (fun z =>
    airyKernel ⟨1,zero_lt_one⟩ (-x) z u * airyKernel ⟨1,zero_lt_one⟩ y z v)
  rw [neg_zero] at he
  rw [← he,integral_Ici_eq_integral_Ioi]
  simp_rw [product_shift,integral_mul_const,integral_const_mul]

private theorem heat_shift {x y : ℝ} (h : x < y) (u v : ℝ) :
    heatKernel ⟨y-x,sub_pos.mpr h⟩ u v =
      Real.exp (x^3/3-x*(u+x^2)) *
        (Real.exp (-((u+x^2-(v+y^2))^2)/(4*(y-x)) -
          (y-x)*(u+x^2+(v+y^2))/2 + (y-x)^3/12) /
          Real.sqrt (4*Real.pi*(y-x))) * (Real.exp (y^3/3-y*(v+y^2)))⁻¹ := by
  rw [heatKernel,← Real.exp_neg,← mul_div_assoc,div_mul_eq_mul_div,
    ← Real.exp_add,← Real.exp_add]
  congr 2
  field_simp [sub_ne_zero.mpr h.ne']
  ring

theorem conjugation (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    mqrExtendedKernel (singleWedge 0 0) ⟨1,zero_lt_one⟩ ξ hξ =
    Fredholm.conjugate (weight ξ) (fun u v => kernel ξ (shift ξ u) (shift ξ v)) := by
  funext u v
  unfold mqrExtendedKernel Fredholm.conjugate
  simp_rw [single_height]
  rw [integral_indicator measurableSet_Iic,integral_shift]
  simp only [kernel,weight,shift,Units.val_mk0]
  rw [extended,mul_sub (Real.exp _),sub_mul (Real.exp _ * _)]
  congr 1
  rw [orderedHeat]
  by_cases h : u.1 < v.1
  · rw [dite_eq_left h,ite_eq_left (hξ h),heat_shift (hξ h)]
  · rw [dite_eq_right h,ite_eq_right (mt hξ.lt_iff_lt.mp h),mul_zero,zero_mul]

end
end KPZ.AiryTwo
