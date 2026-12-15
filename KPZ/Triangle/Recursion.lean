module

public import KPZ.Triangle.Factors

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set
variable {i j k m n : ℕ} {u v : ℝ}
variable {t : Table (2*m)} {w : Strip m} {x : Row m}

theorem split_half {x : Row (m+1)} (hx : x ∈ Ordered (m+1) u) :
    (∫ w, halfDensity u x w) = ∫ y in Same u x, exp (-∑ i, y i) *
      ∫ z in Short y, exp (∑ i, z i) * ∫ w, halfDensity u z w := by
  let g (y : Row (m+1)) (z : Row m) (w : Strip m) :=
    (Same u x).indicator (fun y => (Short y).indicator (fun z =>
      exp (-∑ i, y i) * (exp (∑ i, z i) * halfDensity u z w)) z) y
  have he := split_integral (peel m) (g := g) (half_integrable u x) (half_factor hx)
  rw [he,← integral_indicator (measurable_same u x)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ Same u x
  · rw [indicator_of_mem hy,← integral_const_mul,← integral_indicator (measurable_short y)]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ Short y
    · simp only [g,indicator_of_mem hy,indicator_of_mem hz,integral_const_mul]
    simp only [g,indicator_of_mem hy,indicator_of_notMem hz,integral_zero]
  simp only [g,indicator_of_notMem hy,integral_zero]

theorem arm_integral (hx : x ∈ Ordered m u) :
    arm u x = exp ((∑ i, x i)/2) * ∫ w, halfDensity u x w := by
  induction m with
  | zero => simp [arm_zero,half_zero]
  | succ m ih =>
    rw [split_half hx,arm_succ]
    congr 1
    apply setIntegral_congr_fun (measurable_same _ _)
    intro y hy
    dsimp only
    congr 1
    apply setIntegral_congr_fun (measurable_short _)
    intro z hz
    dsimp only
    rw [ih (ordered_short (ordered_same hx hy) hz),← mul_assoc,← exp_add,add_halves]

theorem split_full (m : ℕ) (u : ℝ) :
    (∫ t, fullDensity u (2*m) t) =
      ∫ x : Row m, exp (∑ i, x i) * (∫ w, halfDensity u x w)^2 := by
  let g (x : Row m) (r s : Strip m) :=
    exp (∑ i, x i) * halfDensity u x r * halfDensity u x s
  have he := split_integral (combine m) (g := g) (full_integrable u _) (full_factor u)
  rw [he]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [g,integral_const_mul,integral_mul_const,sq,mul_assoc]

theorem pattern_integral (m : ℕ) (u : ℝ) :
    (∫ t in pattern (2*m) u, exp (-alternating t)) =
      ∫ x in Ordered m u, (arm u x)^2 := by
  rw [← integral_indicator (measurableSet_pattern _ _),← integral_indicator (measurable_ordered _ _)]
  change (∫ t, fullDensity u (2*m) t) = _
  rw [split_full]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ Ordered m u
  · rw [indicator_of_mem hx,arm_integral hx,mul_pow,sq (exp _),← exp_add,add_halves]
  have hf : ∀ w : Strip m, halfDensity u x w = 0 := fun w =>
    indicator_of_notMem (fun hw => hx (Fan.ordered hw)) _
  simp only [indicator_of_notMem hx,hf,integral_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]

end
end KPZ.Triangle
