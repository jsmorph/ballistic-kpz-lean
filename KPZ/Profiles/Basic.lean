module

public import KPZ.Intrinsic.Stationary

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

def value (j : ℤ) (w : Profile) : ℝ := pin w j

def c (ρ : ProbabilityMeasure Profile) (m : ℕ) : ℝ :=
  ∫ w, |value m w| ∂(ρ : Measure Profile)

theorem c_nonneg (ρ : ProbabilityMeasure Profile) (m : ℕ) : 0 ≤ c ρ m :=
  integral_nonneg fun _ => abs_nonneg _

@[fun_prop]
theorem continuous_value (j : ℤ) : Continuous (value j) :=
  (continuous_coordinate j).comp continuous_pin

theorem integrable_value (hρ : StationarySlopes ρ) (j : ℤ) :
    Integrable (value j) (ρ : Measure Profile) :=
  (centered_pin hρ.integrable hρ.centered j).1

@[simp]
theorem value_zero (w : Profile) : value 0 w = 0 := by simp [value]

theorem value_add (i j : ℤ) (w : Profile) :
    value (i+j) w = value i (shift j w) + value j w := by
  simp [value,pin_shift]

theorem mean_abs_add (hρ : StationarySlopes ρ) (i j : ℤ) :
    (∫ w, |value (i+j) w| ∂(ρ : Measure Profile)) ≤
      (∫ w, |value i w| ∂(ρ : Measure Profile)) + (∫ w, |value j w| ∂(ρ : Measure Profile)) := by
  have hi : Integrable (fun w => |value i (shift j w)|) (ρ : Measure Profile) :=
    (hρ.translation j).integrable_comp_of_integrable (integrable_value hρ i).abs
  have hj := (integrable_value hρ j).abs
  rw [← integral_preserving (hρ.translation j) (continuous_value i).abs.measurable,
    ← integral_add hi hj]
  exact integral_mono (integrable_value hρ _).abs (hi.add hj) fun w => by
    simp only [value_add]
    exact abs_add_le _ _

theorem mean_abs_neg (hρ : StationarySlopes ρ) (i : ℤ) :
    (∫ w, |value (-i) w| ∂(ρ : Measure Profile)) =
      ∫ w, |value i w| ∂(ρ : Measure Profile) := by
  rw [← integral_preserving (hρ.reflection 0) (continuous_value i).abs.measurable]
  simp only [value,pin_reflect]

theorem mean_abs_mul (hρ : StationarySlopes ρ) (j : ℤ) (m : ℕ) :
    (∫ w, |value (j*m) w| ∂(ρ : Measure Profile)) ≤ |(j:ℝ)| * c ρ m := by
  have hn (n : ℕ) : (∫ w, |value ((n:ℤ)*m) w| ∂(ρ : Measure Profile)) ≤ n*c ρ m := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,Nat.cast_succ,add_mul,one_mul]
      exact (mean_abs_add hρ _ _).trans (add_le_add_left ih _)
  rcases Int.natAbs_eq j with hj|hj
  · rw [hj,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hn _
  · convert hn j.natAbs using 1
    · conv_lhs => rw [hj,neg_mul,mean_abs_neg hρ]
    · conv_lhs => rw [hj,Int.cast_neg,abs_neg,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]

theorem multiple_tail (hρ : StationarySlopes ρ) (j : ℤ) (m : ℕ) (ha : 0 < a) :
    (ρ : Measure Profile).real {w | a < |value (j*m) w|} ≤ |(j:ℝ)| * c ρ m / a := by
  rw [le_div_iff₀' ha]
  exact LE.le.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (fun w h => (show a < |value (j*m) w| from h).le)) ha.le)
    ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_value hρ _).abs a).trans (mean_abs_mul hρ j m))

end
end KPZ.Profiles
