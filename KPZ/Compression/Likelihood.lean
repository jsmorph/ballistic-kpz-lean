module

public import KPZ.PoissonWords
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

namespace KPZ.Compression

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

def ratio (N : ℕ) (u t : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (N * ((t : ℝ) - u)) * ((u : ℝ) / t)^k)

theorem ratio_weight (N : ℕ) (u : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) (k : ℕ) :
    ratio N u t k * weight N t k = weight N u k := by
  have ht' : 0 < (t : ℝ) := ht
  rw [ratio, weight, weight, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_pow, ← mul_div_assoc, mul_mul_mul_comm, ← exp_add,
    show N * ((t : ℝ) - u) + -(N : ℝ) * t = -(N : ℝ) * u by ring,
    div_mul_cancel₀ _ (by positivity)]

theorem ratio_sq (N : ℕ) (u : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) (k : ℕ) :
    ratio N u t k ^ 2 = ENNReal.ofReal (exp (N * ((u : ℝ) - t)^2 / t)) *
      ratio N (u^2 / t) t k := by
  have ht' : 0 < (t : ℝ) := ht
  rw [ratio, ratio, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    NNReal.coe_div, NNReal.coe_pow]
  congr 1
  rw [mul_pow, ← mul_assoc, ← exp_add, ← pow_mul, mul_comm k, pow_mul,
    sq (exp _), ← exp_add]
  congr 2 <;> field_simp
  ring

theorem ratio_singleton (B : Box) (u : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) (r : History) :
    ratio B.card u t r.length * historyLaw B t {r} = historyLaw B u {r} := by
  let f (w : History) := ratio B.card u t w.length
  have h : (∫⁻ w in {r}, f w ∂historyLaw B t) =
      ∫⁻ _ in {r}, (1 : ℝ≥0∞) ∂historyLaw B u := by
    rw [← lintegral_indicator (measurableSet_singleton _),
      ← lintegral_indicator (measurableSet_singleton _), history_integral, history_integral]
    refine tsum_congr fun k => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    by_cases h : w ∈ ({r} : Set History)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one, mul_comm]
      simp only [f, (mem_words.mp hw).1, ratio_weight _ _ ht]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero, mul_zero]
  simpa only [lintegral_singleton, one_mul] using h

variable {ι : Type*} [Fintype ι]

def law (D : ι → Box) (t : ι → ℝ≥0) : Measure (ι → History) :=
  Measure.pi (fun i => historyLaw (D i) (t i))

instance (D : ι → Box) (t : ι → ℝ≥0) : IsProbabilityMeasure (law D t) := by
  unfold law
  infer_instance

def likelihood (D : ι → Box) (u t : ι → ℝ≥0) (x : ι → History) : ℝ≥0∞ :=
  ∏ i, ratio (D i).card (u i) (t i) (x i).length

def cost (D : ι → Box) (u t : ι → ℝ≥0) : ℝ :=
  ∑ i, (D i).card * ((u i : ℝ) - t i)^2 / t i

theorem likelihood_sq (D : ι → Box) (u : ι → ℝ≥0) {t : ι → ℝ≥0}
    (ht : ∀ i, 0 < t i) (x : ι → History) :
    likelihood D u t x ^ 2 =
      ENNReal.ofReal (exp (cost D u t)) * likelihood D (u^2 / t) t x := by
  rw [likelihood, likelihood, cost, exp_sum, ENNReal.ofReal_prod_of_nonneg (by intros; positivity),
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => ratio_sq _ _ (ht i) _

theorem likelihood_integral (D : ι → Box) (u : ι → ℝ≥0) {t : ι → ℝ≥0}
    (ht : ∀ i, 0 < t i) (A : Set (ι → History)) :
    ∫⁻ x in A, likelihood D u t x ∂law D t = law D u A := by
  calc
    _ = ∫⁻ _ in A, (1 : ℝ≥0∞) ∂law D u := by
      rw [lintegral_countable _ (Set.to_countable A), lintegral_countable _ (Set.to_countable A)]
      refine tsum_congr fun x => ?_
      rw [one_mul, likelihood, law, law, Measure.pi_singleton, Measure.pi_singleton,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => ratio_singleton _ _ (ht i) _
    _ = _ := by simp

theorem second_moment (D : ι → Box) (u : ι → ℝ≥0) {t : ι → ℝ≥0}
    (ht : ∀ i, 0 < t i) :
    ∫⁻ x, likelihood D u t x ^ 2 ∂law D t = ENNReal.ofReal (exp (cost D u t)) := by
  simp_rw [likelihood_sq D u ht]
  rw [lintegral_const_mul _ Measurable.of_discrete]
  simpa using congrArg (fun a => ENNReal.ofReal (exp (cost D u t)) * a)
    (likelihood_integral D (u^2 / t) ht Set.univ)

private theorem set_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (A : Set Ω) :
    (∫⁻ x in A, f x ∂μ)^2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * μ A := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict A) HolderConjugate.two_two
    hf.aemeasurable (g := fun _ => 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, setLIntegral_one] at h
  have hsq := pow_le_pow_left₀ zero_le h 2
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast] at hsq
  norm_num at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right (lintegral_mono' Measure.restrict_le_self le_rfl) zero_le)

theorem comparison (D : ι → Box) (u : ι → ℝ≥0) {t : ι → ℝ≥0}
    (ht : ∀ i, 0 < t i) (A : Set (ι → History)) :
    (law D u).real A ^ 2 ≤ exp (cost D u t) * (law D t).real A := by
  have h := set_integral_sq_le (law D t) (f := likelihood D u t) .of_discrete A
  rw [likelihood_integral D u ht, second_moment D u ht] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) h
  simpa only [measureReal_def, ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos _).le] using hr

end
end KPZ.Compression
