module

public import KPZ.ReferenceShape.RateChange

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}

theorem exp_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Ω → Prop} {X : Ω → ℝ} {A : ℝ}
    (hm : Measurable X)
    (h : (∫⁻ w, Reference.weight s (X w) ∂μ) ≤ ENNReal.ofReal (A*exp t))
    (hA : 0 ≤ A) (hp : ∀ w, ¬P w → r ≤ s*X w) :
    Except μ (A*exp (t-r)) P := by
  have hh := (mul_meas_ge_le_lintegral (f := fun w => Reference.weight s (X w))
    (by fun_prop) (ENNReal.ofReal (exp r))).trans h
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (by positivity)] at hu
  refine le_trans (b := μ.real {w | ENNReal.ofReal (exp r) ≤ Reference.weight s (X w)}) ?_ ?_
  · exact measureReal_mono
      (fun w hw => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hp w hw))) (measure_ne_top _ _)
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),mul_comm]
  exact hu

namespace Direction

variable (D : Direction m j)

theorem upper (hs : 0 < s) (hab : b.val-a.val = s) (hbc : c.val-b.val = s)
    (ha : D.energy b.val - D.energy a.val ≤ t)
    (hb : D.energy c.val - D.energy b.val ≤ t) (r : ℝ) :
    Except (process b) (2*exp (t-s*r)) (fun w => Reference.height m w j < D.center+r) := by
  have he (x y : Rate) (h : y.val-x.val = s) (hh : D.energy y.val-D.energy x.val ≤ t) :
      rainsFactor x y m j ≤ exp (s*(2*m+D.center)+t) := by
    rw [← log_le_iff_le_exp (rainsFactor_pos _ _ _ _)]
    have hu := D.cost_energy x y
    rw [h] at hu
    linarith
  have hu := (process_transform hs.le hab hbc m D.endpoints.1).trans
    (ENNReal.ofReal_le_ofReal ((add_le_add (he a b hab ha) (he b c hbc hb)).trans_eq
      (two_mul _).symm))
  rw [show t-s*r = s*(2*m+D.center)+t - s*(2*m+D.center+r) by ring]
  refine exp_test (X := fun w => Reference.height m w j + 2*m)
    (by unfold Reference.height; fun_prop) hu (by norm_num) ?_
  intro w hw
  exact mul_le_mul_of_nonneg_left (by linarith only [le_of_not_gt hw]) hs.le

theorem forced (hs : 0 < s) (ha : a.val ∈ bulk) (hb : b.val ∈ bulk)
    (he : a.val-b.val = 16*s) (hr : b.val = D.rate.val ∨ a.val = D.rate.val) :
    Except ((iid (stepLaw a)).prod (process b)) (exp (-(m*s^3)))
      (fun w => D.center + 64*m*s^2 + 2*m ≤ wedge m j w.1 w.2.1 w.2.2) := by
  let r := (b.val-a.val)*(D.center+64*m*s^2+2*m)
  have hh : (∫⁻ w : Row × State, Reference.weight (b.val-a.val) (wedge m j w.1 w.2.1 w.2.2)
      ∂(iid (stepLaw a)).prod (process b)) ≤
      ENNReal.ofReal (1 * exp (log (rainsFactor a b m j))) := by
    rw [one_mul,exp_log (rainsFactor_pos a b m j)]
    exact (wedge_transform a b m D.endpoints.1).le
  refine (exp_test (r := r) (measurable_wedge m j) hh zero_le_one ?_).mono ?_
  · intro w hw
    refine mul_le_mul_of_nonpos_left ?_ (by linarith only [hs,he])
    exact (not_le.mp hw).le
  rw [one_mul,exp_le_exp]
  have hc := D.energy_gap hb ha hs he hr
  have hu := D.cost_energy a b
  unfold r
  have hv : b.val-a.val = -(16*s) := by linarith
  rw [hv] at hu ⊢
  linarith only [hu,hc,show 0 ≤ (m:ℝ)*s^3 by positivity]

end Direction

end
end KPZ.ReferenceShape
