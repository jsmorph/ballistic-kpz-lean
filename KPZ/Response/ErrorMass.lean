module

public import KPZ.Response.ArrivalBox

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Fields Calibration

namespace Truncation

open scoped Classical

def exception (n : ℝ≥0) (z : ℤ) (D : ℝ) : Set Slices :=
  {p | p.1 ∈ longStart n z} ∪ {p | z ∈ sites n ∧ p.2 ∈ badSlope n D}

def envelope (n : ℝ≥0) (z : ℤ) : ℝ :=
  exp (-(z.natAbs:ℝ)/8) + if z ∈ sites n then 1 else 0

def errorScale (n : ℝ≥0) (C : ℝ) : ℝ :=
  √(3+C)*(n:ℝ)^5*exp (-scale n/2)

variable {n s t : ℝ≥0} {C D : ℝ}

theorem exception_measurable (n : ℝ≥0) (z : ℤ) (D : ℝ) :
    MeasurableSet (exception n z D) :=
  ((longStart_measurable n z).preimage measurable_fst).union
    ((MeasurableSet.const _).inter ((badSlope_measurable n D).preimage measurable_snd))

theorem envelope_pos (n : ℝ≥0) (z : ℤ) : 0 < envelope n z := by
  unfold envelope
  split <;> positivity

theorem errorScale_nonneg (n : ℝ≥0) (C : ℝ) : 0 ≤ errorScale n C := by
  unfold errorScale
  positivity

private theorem envelope_sq (n : ℝ≥0) (z : ℤ) :
    exp (-(z.natAbs:ℝ)/4) + (if z ∈ sites n then 1 else 0) ≤ (envelope n z)^2 := by
  have h : exp (-(z.natAbs:ℝ)/4) = exp (-(z.natAbs:ℝ)/8)^2 := by
    rw [sq,← exp_add]
    congr 1
    ring
  rw [h,envelope]
  split <;> nlinarith [exp_pos (-(z.natAbs:ℝ)/8)]

theorem exception_bound (hn : 8 ≤ (n:ℝ)) (hs : (s:ℝ) ≤ (n:ℝ)^2) (hC : 1 ≤ C)
    (h : (clocks t).real (badSlope n D) ≤ C*(n:ℝ)^10*exp (-scale n)) (z : ℤ) :
    ((clocks s).prod (clocks t)).real (exception n z D) ≤
      (errorScale n C * envelope n z)^2 := by
  let μ := (clocks s).prod (clocks t)
  let B := (3+C)*(n:ℝ)^10*exp (-scale n)
  have hC₀ := zero_lt_one.trans_le hC
  have hB : 0 ≤ B := by unfold B; positivity
  have h₁ : μ.real {p | p.1 ∈ longStart n z} ≤ B * exp (-(z.natAbs:ℝ)/4) := by
    rw [show {p : Slices | p.1 ∈ longStart n z} = Prod.fst ⁻¹' longStart n z from rfl,
      measurePreserving_fst.measureReal_preimage (longStart_measurable n z).nullMeasurableSet]
    refine (start_bound hn hs z).trans ?_
    unfold B
    gcongr
    · linarith
    · linarith
    · norm_num
  have h₂ : μ.real {p | z ∈ sites n ∧ p.2 ∈ badSlope n D} ≤
      B * (if z ∈ sites n then 1 else 0) := by
    by_cases hz : z ∈ sites n
    · simp only [hz,true_and,ite_true,mul_one]
      rw [show {p : Slices | p.2 ∈ badSlope n D} = Prod.snd ⁻¹' badSlope n D from rfl,
        measurePreserving_snd.measureReal_preimage (badSlope_measurable n D).nullMeasurableSet]
      exact h.trans (by unfold B; gcongr; linarith)
    · simp [hz]
  have he : (errorScale n C)^2 = B := by
    rw [errorScale,mul_pow,mul_pow,sq_sqrt (by positivity),← pow_mul,sq (exp _),← exp_add,
      show -scale n/2 + -scale n/2 = -scale n by ring]
  rw [mul_pow,he]
  refine (measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (envelope_sq _ _) hB

private theorem summable_decay :
    Summable (fun z : ℤ => exp (-(z.natAbs:ℝ)/8)) := by
  have hh : Summable (fun m : ℕ => exp (-(m:ℝ)/8)) := by
    refine (summable_geometric_of_lt_one (exp_pos (-1/8)).le
      (exp_lt_one_iff.mpr (by norm_num))).congr fun m => ?_
    rw [← exp_nat_mul]
    congr 1
    ring
  simpa [summable_int_iff_summable_nat_and_neg] using And.intro hh hh

private theorem summable_inside (n : ℝ≥0) :
    Summable (fun z : ℤ => if z ∈ sites n then (1:ℝ) else 0) := by
  apply summable_of_hasFiniteSupport
  exact (sites n).finite_toSet.subset (by intro z hz; by_contra hn; exact hz (ite_eq_right hn))

theorem summable_envelope (n : ℝ≥0) : Summable (envelope n) :=
  summable_decay.add (summable_inside n)

theorem envelope_sum :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ≥0, 1 ≤ (n:ℝ) → ∑' z, envelope n z ≤ B*(n:ℝ)^4 := by
  let A := ∑' z : ℤ, exp (-(z.natAbs:ℝ)/8)
  have hA : 0 ≤ A := tsum_nonneg fun _ => (exp_pos _).le
  refine ⟨A+3,by positivity,fun n hn => ?_⟩
  unfold envelope
  rw [summable_decay.tsum_add (summable_inside n),tsum_eq_sum (s := sites n)
    (f := fun z : ℤ => if z ∈ sites n then (1:ℝ) else 0) (fun _ hz => by simp [hz]),
    Finset.sum_boole,Finset.filter_eq_self.mpr (fun _ h => h),sites,window_card]
  change A + _ ≤ _
  push_cast
  linarith only [Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^4),
    le_mul_of_one_le_right hA (one_le_pow₀ hn (n := 4)),one_le_pow₀ hn (n := 4)]

end Truncation

end Response

end
end KPZ
