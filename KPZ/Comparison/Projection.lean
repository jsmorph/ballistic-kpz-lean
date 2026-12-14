module

public import KPZ.Lattice.Count
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace KPZ.Comparison

open Real Penalty
noncomputable section

def radius (x y : ℝ) := √(x^2+y^2)

def span (z y : Point) := radius (y.1-z.1) (y.2-z.2)

variable {x y s u v : ℝ}

theorem radius_nonneg (x y : ℝ) : 0 ≤ radius x y := sqrt_nonneg _

theorem radius_sq (x y : ℝ) : radius x y ^ 2 = x^2+y^2 :=
  sq_sqrt (by positivity)

theorem abs_le_radius (x y : ℝ) : |x| ≤ radius x y := by
  rw [radius,le_sqrt (abs_nonneg _) (by positivity),sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem abs_cast (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem span_le_step (z y : Point) : span z y ≤ Lattice.step z y := by
  have h (x y : ℝ) : radius x y ≤ |x|+|y| := by
    rw [radius,sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith [sq_abs x,sq_abs y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  simpa only [span,Lattice.step,Nat.cast_add,abs_cast,Int.cast_sub] using
    h (y.1-z.1) (y.2-z.2)

theorem components (hu : u^2 + v^2 = 1) (x y : ℝ) :
    (u*x+v*y)^2 + (u*y-v*x)^2 = radius x y ^ 2 := by
  rw [radius_sq]
  linear_combination (x^2+y^2)*hu

theorem projection_le (hu : u^2 + v^2 = 1) (x y : ℝ) :
    u*x+v*y ≤ radius x y := by
  nlinarith [components hu x y,sq_nonneg (u*y-v*x),radius_nonneg x y]

theorem direction (x y : ℝ) :
    ∃ u v : ℝ, u^2+v^2 = 1 ∧ radius x y = u*x+v*y := by
  rcases (radius_nonneg x y).eq_or_lt with h|h
  · have hx : x = 0 := abs_nonpos_iff.mp ((abs_le_radius x y).trans h.ge)
    exact ⟨1,0,by norm_num,by rw [← h,hx]; ring⟩
  refine ⟨x/radius x y,y/radius x y,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,← radius_sq,div_self (by positivity)]
  field_simp
  linarith [radius_sq x y]

theorem transverse (hu : u^2+v^2 = 1) (x y s : ℝ) :
    s*|u*y-v*x| ≤ s^2/2*radius x y + (radius x y-(u*x+v*y)) := by
  rcases (radius_nonneg x y).eq_or_lt with h|h
  · have hx : u*y-v*x = 0 := by
      have he := components hu x y
      rw [← h] at he
      nlinarith [sq_nonneg (u*x+v*y)]
    rw [hx,abs_zero,mul_zero,← h,mul_zero,zero_add]
    exact sub_nonneg.mpr ((projection_le hu x y).trans h.ge)
  apply le_of_mul_le_mul_right _ h
  have he : |u*y-v*x|^2 ≤ 2*radius x y*(radius x y-(u*x+v*y)) := by
    rw [sq_abs]
    nlinarith [components hu x y,sq_nonneg (radius x y-(u*x+v*y))]
  linarith [sq_nonneg (s*radius x y - |u*y-v*x|)]

theorem projection_cost (hu : u^2+v^2 = 1) (ha : 1/2 ≤ |u|) (hs : 0 ≤ s)
    (x y : ℝ) : s^2/2*|x| + s/2*|y-v/u*x| ≤
      (1+s^2)*radius x y - (u*x+v*y) := by
  have hn : u ≠ 0 := abs_pos.mp (by linarith)
  have ht : s/2*|y-v/u*x| ≤ s*|u*y-v*x| := by
    rw [show u*y-v*x = u*(y-v/u*x) by field_simp,abs_mul,← mul_assoc]
    gcongr
    linarith [mul_le_mul_of_nonneg_left ha hs]
  linarith [transverse hu x y s,
    mul_le_mul_of_nonneg_left (abs_le_radius x y) (sq_nonneg s)]

end
end KPZ.Comparison
