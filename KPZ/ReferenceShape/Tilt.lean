module

public import KPZ.ReferenceShape.Chernoff

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}

structure Tilt (m : ℕ) (j : ℤ) extends Direction m j where
  step : ℝ
  pos : 0 < step
  small : step ≤ 1/4096

namespace Tilt

variable (T : Tilt m j)

def error := exp (-(m*T.step^3))

def budget := m*T.step^2

theorem error_pos : 0 < T.error := exp_pos _

theorem budget_nonneg : 0 ≤ T.budget := by unfold budget; positivity

theorem shifted_bulk (p : ℝ) (hp : |p| ≤ 257 := by norm_num) :
    T.rate.val + p*T.step ∈ bulk := by
  have h : |p*T.step| ≤ 1/8 := by
    rw [abs_mul,abs_of_pos T.pos]
    linarith only [mul_le_mul_of_nonneg_right hp T.pos.le,T.small]
  constructor <;> linarith only [T.near.1,T.near.2,(abs_le.mp h).1,(abs_le.mp h).2]

def shifted (p : ℝ) (hp : |p| ≤ 257 := by norm_num) : Rate :=
  ⟨_,bulk_inside (T.shifted_bulk p hp)⟩

theorem shifted_zero : T.shifted 0 = T.rate := by
  ext
  simp [shifted]

theorem shifted_diff (p q : ℝ) (hp : |p| ≤ 257) (hq : |q| ≤ 257) :
    (T.shifted p hp).val - (T.shifted q hq).val = (p-q)*T.step := by
  simp only [shifted]
  ring

theorem shifted_abs (p : ℝ) (hp : |p| ≤ 257) (hr : |p| ≤ r) :
    |(T.shifted p hp).val-T.rate.val| ≤ r*T.step := by
  simp only [shifted,add_sub_cancel_left,abs_mul,abs_of_pos T.pos]
  exact mul_le_mul_of_nonneg_right hr T.pos.le

theorem upper (p r : ℝ) (hp : |p| ≤ 256) (hr : |p|+1 ≤ r) :
    Except (process (T.shifted p (by linarith))) (2*T.error)
      (fun w => Reference.height m w j < T.center+(32*r^2+1)*T.budget) := by
  have ha : |p-1| ≤ 257 := abs_sub p 1 |>.trans (by rw [abs_one]; linarith)
  have hb : |p| ≤ 257 := by linarith
  have hc : |p+1| ≤ 257 := abs_add_le p 1 |>.trans (by rw [abs_one]; linarith)
  have h₁ : (T.shifted p hb).val - (T.shifted (p-1) ha).val = T.step := by
    rw [shifted_diff];ring
  have h₂ : (T.shifted (p+1) hc).val - (T.shifted p hb).val = T.step := by
    rw [shifted_diff];ring
  have hn := T.shifted_abs p hb (by linarith : |p| ≤ r)
  have hu := T.toDirection.energy_upper (T.shifted_bulk _ ha) (T.shifted_bulk _ hb)
    (sub_pos.mp (h₁.trans_gt T.pos)) (T.shifted_abs _ ha
      (le_trans (abs_sub _ _) (by simpa using hr))) hn
  have hv := T.toDirection.energy_upper (T.shifted_bulk _ hb) (T.shifted_bulk _ hc)
    (sub_pos.mp (h₂.trans_gt T.pos)) hn (T.shifted_abs _ hc
      (le_trans (abs_add_le _ _) (by simpa using hr)))
  have h₁' := h₁
  have h₂' := h₂
  simp only [shifted] at h₁' h₂'
  rw [h₁'] at hu
  rw [h₂'] at hv
  have h := T.toDirection.upper T.pos h₁ h₂ hu hv ((32*r^2+1)*T.budget)
  unfold error
  convert h using 4
  unfold budget
  ring

theorem central :
    Except (process T.rate) (2*T.error)
      (fun w => Reference.height m w j < T.center+64*T.budget) := by
  have h := T.upper 0 1 (by norm_num) (by norm_num)
  rw [T.shifted_zero] at h
  exact h.imp fun w hw => by linarith only [hw,T.budget_nonneg]

theorem far (p : ℝ) (hp : |p| ≤ 256) :
    Except (process (T.shifted p (by linarith))) (2*T.error)
      (fun w => Reference.height m w j < T.center+3000000*T.budget) :=
  (T.upper p 257 hp (by linarith)).imp fun w hw => by linarith only [hw,T.budget_nonneg]

end Tilt

end
end KPZ.ReferenceShape
