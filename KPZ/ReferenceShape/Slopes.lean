module

public import KPZ.ReferenceShape.Walk

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}

theorem slope_mono (h : a.val ≤ b.val) : slope a ≤ slope b := by
  unfold Reference.slope
  exact sub_le_sub (one_div_le_one_div_of_le (sub_pos.mpr b.property.2) (by linarith))
    (one_div_le_one_div_of_le a.property.1 h)

theorem reciprocal (ha : x ∈ bulk) (hb : y ∈ bulk) :
    1 ≤ 1/(x*y) ∧ 1/(x*y) ≤ 16 ∧ (x+y ≤ 1 → 4 ≤ 1/(x*y)) := by
  have hp := (bulk_inside ha).1
  have hq := (bulk_inside hb).1
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [mul_le_mul ha.2 hb.2 hq.le (by norm_num : (0:ℝ) ≤ 3/4)]
  · nlinarith only [mul_le_mul ha.1 hb.1 (by norm_num : (0:ℝ) ≤ 1/4) hp.le]
  intro h
  nlinarith only [sq_nonneg (x-y),mul_le_mul h h (by positivity) zero_le_one]

theorem slope_bounds (ha : a.val ∈ bulk) (hb : b.val ∈ bulk) (h : a.val ≤ b.val) :
    5*(b.val-a.val) ≤ slope b-slope a ∧ slope b-slope a ≤ 32*(b.val-a.val) := by
  have hm {x : ℝ} (hx : x ∈ bulk) : 1-x ∈ bulk := by
    constructor <;> linarith [hx.1,hx.2]
  obtain ⟨hl,hu,hs⟩ := reciprocal ha hb
  obtain ⟨hl',hu',hs'⟩ := reciprocal (hm ha) (hm hb)
  have he : slope b-slope a =
      (1/(a.val*b.val)+1/((1-a.val)*(1-b.val)))*(b.val-a.val) := by
    have h₁ := a.property.1
    have h₂ := b.property.1
    have h₃ := sub_pos.mpr a.property.2
    have h₄ := sub_pos.mpr b.property.2
    unfold Reference.slope
    field_simp
    ring
  rw [he]
  refine ⟨mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right (by linarith only [hu,hu']) (sub_nonneg.mpr h)⟩
  rcases le_total (a.val+b.val) 1 with hh|hh
  · linarith only [hs hh,hl']
  linarith only [hl,hs' (by linarith only [hh])]

namespace Tilt

variable (T : Tilt m j)

theorem rise (p q : ℝ) (h : p ≤ q)
    (hp : |p| ≤ 257 := by norm_num) (hq : |q| ≤ 257 := by norm_num) :
    5*((q-p)*T.step) ≤ slope (T.shifted q hq)-slope (T.shifted p hp) ∧
    slope (T.shifted q hq)-slope (T.shifted p hp) ≤ 32*((q-p)*T.step) := by
  rw [← T.shifted_diff _ _ hq hp]
  apply slope_bounds (T.shifted_bulk p hp) (T.shifted_bulk q hq)
  rw [← sub_nonneg,T.shifted_diff]
  exact mul_nonneg (sub_nonneg.mpr h) T.pos.le

end Tilt

end
end KPZ.ReferenceShape
