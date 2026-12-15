module

public import KPZ.AiryOne.Fredholm.Defs
public import KPZ.AiryOne.Transform
import KPZDirectedLandscape.KPZFixedPoint.AiryUnit.VerticalLine
import KPZDirectedLandscape.Airy.Decay.FixedLine

@[expose] public section

namespace KPZ.AiryOne

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint MeasureTheory
noncomputable section

variable {x M c : ℝ}

def free (x z u : ℝ) : ℝ := airyKernel ⟨1,zero_lt_one⟩ x z u

theorem free_eq (x z u : ℝ) :
    free x z u = Real.exp (2*x^3/3 + x*(u-z)) * Airy.airyAi (u-z+x^2) := by
  rw [free,show airyKernel ⟨1,zero_lt_one⟩ x z u =
      airyKernel ⟨1,zero_lt_one⟩ (-(-x)) z u by rw [neg_neg],
    airyKernel_unit_neg_eq (-x),airyKernel_unit_zero_eq_airyAi,sub_zero,neg_sq]
  congr 2
  ring

theorem free_bound (h : 1 ≤ x+M) :
    ∃ C : ℝ, 0 < C ∧ ∀ z u : ℝ, |free x z u| ≤ C * Real.exp (-M*(u-z)) := by
  let a := x+M
  have ha : 0 < a := zero_lt_one.trans_le h
  refine ⟨Real.sqrt Real.pi / (2*Real.pi) * Real.exp (2*x^3/3+a^3/3-a*x^2),by positivity,?_⟩
  intro z u
  rw [free_eq,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left
    (Airy.abs_airyAi_le_gaussian_line ⟨a,ha⟩ h (u-z+x^2)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  unfold a
  ring

private theorem product_shift (x y u v z : ℝ) :
    free (-x) (-z) u * free y z v =
      Real.exp (2*(y^3-x^3)/3-x*u+y*v) *
        (Real.exp ((-x-y)*z) * Airy.airyAi (u+x^2+z) * Airy.airyAi (v+y^2-z)) := by
  rw [free_eq,free_eq,mul_mul_mul_comm,← Real.exp_add,neg_sq,sub_neg_eq_add,
    add_right_comm u, show v-z+y^2 = v+y^2-z by ring,
    show 2*(-x)^3/3 + -x*(u+z) + (2*y^3/3 + y*(v-z)) =
       2*(y^3-x^3)/3-x*u+y*v+(-x-y)*z by ring, Real.exp_add]
  ring

theorem scaledCommon_eq (h : c^3 = 2) (x y u v : ℝ) :
    scaledCommon c x y u v = Real.exp ((y-x)*(u+v)/2+(y-x)^3/6) *
      Airy.airyAi ((u+v+(y-x)^2/2)/c) / c := by
  have h₄ : (c^2)^2 = 2*c := by rw [← pow_mul,show 2*2 = 3+1 by decide,pow_succ,h]
  have h₆ : (c^2)^3 = 4 := by rw [← pow_mul,mul_comm 2 3,pow_mul,h]; norm_num
  rw [scaledCommon,common,← sub_div,← add_div,div_pow,h₄,div_pow,h₆,
    div_mul_div_comm,← pow_succ,h]
  rw [show (u+v)/c + (y-x)^2/(2*c) = (u+v+(y-x)^2/2)/c by ring,
    show 2*((y-x)^3/4)/3 = (y-x)^3/6 by ring]
  ring

theorem free_convolution (hc : 0 < c) (h : c^3 = 2) (x y u v : ℝ) :
    (∫ z, free (-x) (-z) u * free y z v) = scaledCommon c x y u v := by
  simp_rw [product_shift,integral_const_mul]
  rw [convolution hc h,scaledCommon_eq h,
    show u+x^2+(v+y^2)-(-x-y)^2/2 = u+v+(y-x)^2/2 by ring,
    ← mul_div_assoc,← mul_assoc,← Real.exp_add]
  congr 3
  ring

end
end KPZ.AiryOne
