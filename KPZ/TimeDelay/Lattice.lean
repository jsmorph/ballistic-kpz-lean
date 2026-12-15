module

public import KPZ.TimeDelay.Window

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint Profiles Intrinsic KPZDirectedLandscape Geodesics Intervals Interpolation

variable {A E k K x y b c w t : ℝ} {n : ℕ} {s : ℝ≥0} {ω : Slice} {η : Timeline}

def Between (t R k K E : ℝ) (ω : Slice) :=
  ∀ i : ℤ, |(i:ℝ)| ≤ R → ∀ j : ℤ, |(j:ℝ)| ≤ R →
    k*((j:ℝ)-i)^2/t - E ≤ speed*t - score0 i j ω ∧
    speed*t - score0 i j ω ≤ K*((j:ℝ)-i)^2/t + E

theorem measurable_between (t R k K E : ℝ) :
    MeasurableSet {ω | Between t R k K E ω} := by
  simp only [Between,Set.ofPred_forall,Set.ofPred_and]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_le measurable_const (by fun_prop)).inter
    (measurableSet_le (by fun_prop) measurable_const)

private theorem lattice (hn : 0 < n) (hw : 0 < w) (a : ℝ) (i j : ℤ) :
    fieldAt (Spatial.layer n w a η) 0 1 zero_lt_one (j/w) (i/w) =
      -(speed*n - score0 i j (Spatial.history n η))/a := by
  have he := FlatProfile.layer_value hn hw a η i (j/w)
  rw [mul_div_cancel₀ _ hw.ne',line_int] at he
  simp only [offer,ContinuousMap.zero_apply,zero_add] at he
  rw [neg_sub]
  exact he

theorem scaled_bounds {a z : ℝ} (ha : 0 < a) (hw : 0 < w) (ht : 0 < t)
    (he : a*t = k*w^2)
    (h : |-z/a + (x/w-y/w)^2| < 1/2*(x/w-y/w)^2 + E) :
    (k/2)*(y-x)^2/t - a*E ≤ z ∧ z ≤ (3*k/2)*(y-x)^2/t + a*E := by
  have hh : a*(x/w-y/w)^2 = k*(y-x)^2/t := by
    rw [← sub_div,div_pow,← mul_div_assoc,div_eq_div_iff (by positivity) ht.ne']
    linear_combination (x-y)^2*he
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have hl := mul_lt_mul_of_pos_left h₁ ha
  have hu := mul_lt_mul_of_pos_left h₂ ha
  have hz : a*(-z/a) = -z := mul_div_cancel₀ _ ha.ne'
  simp only [div_eq_mul_inv] at hh hl hu hz ⊢
  constructor <;> linarith only [hh,hl,hu,hz]

theorem unit_identity (ht : 0 < t) (hb : 0 < b) (c : ℝ) :
    c*t^(1/3:ℝ)*t = c/b^2*(b*t^(2/3:ℝ))^2 := by
  have he : t^(1/3:ℝ)*t = (t^(2/3:ℝ))^2 := by
    rw [← rpow_mul_natCast ht.le,show (2/3:ℝ)*(↑(2:ℕ):ℝ) = 1/3+1 by push_cast;ring,
      rpow_add ht,rpow_one]
  rw [mul_assoc,he,mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem InWindow.integer (h : InWindow A E (Spatial.layer n (b*(n:ℝ)^(2/3:ℝ))
    (c*cubeScale n) η)) (hn : 0 < n) (hb : 0 < b) (hc : 0 < c) :
    Between n (A*(b*(n:ℝ)^(2/3:ℝ))) (c/b^2/2) (3*(c/b^2)/2) (c*cubeScale n*E)
      (Spatial.history n η) := by
  have hw : 0 < b*(n:ℝ)^(2/3:ℝ) := by positivity
  have hd (x : ℤ) (hx : |(x:ℝ)| ≤ A*(b*(n:ℝ)^(2/3:ℝ))) :
      (x:ℝ)/(b*(n:ℝ)^(2/3:ℝ)) ∈ Icc (-A) A := by
    rw [mem_Icc,← abs_le,abs_div,abs_of_pos hw]
    exact (div_le_iff₀ hw).mpr hx
  intro i hi j hj
  have hl := h _ (hd j hj) _ (hd i hi)
  rw [lattice hn hw] at hl
  have ha := mul_pos hc (cubeScale_pos (by positivity : 0 < (n:ℝ≥0)))
  apply scaled_bounds ha hw (Nat.cast_pos.mpr hn) _ hl
  rw [cubeScale,NNReal.coe_natCast]
  exact unit_identity (by positivity) hb _

end
end KPZ.TimeDelay
