module

public import KPZ.Reference.DiagonalTail
public import KPZ.Comparison.Endpoint.Events

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}

structure Direction (m : ℕ) (j : ℤ) where
  rate : Rate
  scale : ℝ
  nonneg : 0 ≤ scale
  near : rate.val ∈ Icc (3/8:ℝ) (5/8)
  left : (j:ℝ) = scale * (1-rate.val)^2
  right : (m:ℝ)-j = scale * rate.val^2

def bulk := Icc (1/4:ℝ) (3/4)

theorem bulk_inside (hx : x ∈ bulk) : x ∈ Ioo (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) hx.1,lt_of_le_of_lt hx.2 (by norm_num)⟩

theorem bulk_segment (ha : x ∈ bulk) (hb : y ∈ bulk) (hz : z ∈ Icc x y) :
    z ∈ bulk := ⟨ha.1.trans hz.1,hz.2.trans hb.2⟩

namespace Direction

variable (D : Direction m j)

def center := D.scale - 2*m

theorem length : (m:ℝ) = D.scale * ((1-D.rate.val)^2 + D.rate.val^2) := by
  linarith only [D.left,D.right]

theorem large : (m:ℝ) ≤ D.scale := by
  rw [D.length]
  apply mul_le_of_le_one_right D.nonneg
  nlinarith [D.rate.property.1,D.rate.property.2]

theorem small : D.scale ≤ 2*m := by
  rw [D.length]
  nlinarith only [mul_nonneg D.nonneg (sq_nonneg (2*D.rate.val-1))]

include D in
theorem endpoints : 0 ≤ j ∧ j ≤ m := by
  have hl := D.left.symm ▸ mul_nonneg D.nonneg (sq_nonneg (1-D.rate.val))
  have hr := sub_nonneg.mp (D.right.symm ▸ mul_nonneg D.nonneg (sq_nonneg D.rate.val))
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩

theorem tangent_eq (hx : x ∈ bulk) :
    tangent m j x - D.center = D.scale * (x-D.rate.val)^2 / (x*(1-x)) := by
  have ha := (bulk_inside hx).1
  have hb := sub_pos.mpr (bulk_inside hx).2
  unfold tangent center
  rw [D.right,D.left]
  field_simp
  ring

theorem tangent_bounds (hx : x ∈ bulk) :
    4*m*(x-D.rate.val)^2 ≤ tangent m j x - D.center ∧
    tangent m j x - D.center ≤ 32*m*(x-D.rate.val)^2 := by
  have ha := (bulk_inside hx).1
  have hb := sub_pos.mpr (bulk_inside hx).2
  rw [D.tangent_eq hx,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have hl : 1/16 ≤ x*(1-x) := by nlinarith [hx.1,hx.2]
  have hu : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (2*x-1)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right D.large (sq_nonneg (x-D.rate.val)),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ (m:ℝ)*(x-D.rate.val)^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_right D.small (sq_nonneg (x-D.rate.val)),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (m:ℝ)*(x-D.rate.val)^2 by positivity)]

end Direction

end
end KPZ.ReferenceShape
