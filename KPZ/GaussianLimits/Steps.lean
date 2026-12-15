module

public import KPZ.Brownian.Partition

@[expose] public section

namespace KPZ.GaussianLimits

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Profiles Real
variable {σ : LineLaw} {D V : ℝ≥0} {r : ℝ}

def amplitude (V D : ℝ≥0) (r : ℝ) := √((V:ℝ)*r/D)

def node (r : ℝ) (i : ℤ) := (i:ℝ)/r

def steps (V D : ℝ≥0) (r : ℝ) (f : Line) : Response.Heights :=
  fun i => amplitude V D r * (f (node r i) - f (node r (i-1)))

@[fun_prop] theorem measurable_steps (V D : ℝ≥0) (r : ℝ) : Measurable (steps V D r) := by
  unfold steps
  fun_prop

theorem walk_steps (V D : ℝ≥0) (r : ℝ) (f : Line) (i : ℤ) :
    Response.walk i (steps V D r f) = amplitude V D r * (f (node r i) - f 0) := by
  have h (j : ℤ) : Response.walk j (steps V D r f) -
      Response.walk (j-1) (steps V D r f) = steps V D r f j := by
    rw [Response.walk_sub (by omega : j-1 ≤ j)]
    have hI : Finset.Ioc (j-1) j = {j} := by ext; simp; omega
    rw [hI,Finset.sum_singleton]
  induction i using Int.induction_on with
  | zero => simp [node]
  | succ i ih =>
    have he := h ((i:ℤ)+1)
    simp only [add_sub_cancel_right,steps] at he
    linear_combination he + ih
  | pred i ih =>
    have he := h (-(i:ℤ))
    unfold steps at he ih ⊢
    linear_combination ih - he

theorem steps_law (h : Brownian.Law σ D) (hD : 0 < D) (V : ℝ≥0) (hr : 0 < r) :
    MeasurePreserving (steps V D r) (σ : Measure Line) (Response.walkLaw V) := by
  have ht : Monotone (node r) := fun i j hij =>
    div_le_div_of_nonneg_right (by exact_mod_cast hij) hr.le
  apply h.increments_law (amplitude V D r) (node r) ht (fun _ => V)
  intro i
  have hd := NNReal.coe_pos.mpr hD
  have he : node r i - node r (i-1) = 1/r := by unfold node; push_cast; ring
  rw [he,amplitude,Real.sq_sqrt (by positivity)]
  field_simp

end
end KPZ.GaussianLimits
