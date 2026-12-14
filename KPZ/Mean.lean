module

public import KPZ.Translation

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal
noncomputable section

theorem integral_preserving {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'} (h : MeasurePreserving φ μ ν)
    {f : Ω' → ℝ} (hf : Measurable f) :
    ∫ ω, f (φ ω) ∂μ = ∫ ω, f ω ∂ν := by
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,h.map_eq]

theorem singleton_history (x : ℤ) (n : ℕ) :
    words {x} n = {List.replicate n x} := by
  induction n with
  | zero => simp [words]
  | succ n ih => simp [words,ih,List.replicate_succ]

theorem best_replicate (x : ℤ) (n : ℕ) : best (List.replicate n x) x = n := by
  have hl : ∀ n, ∃ w, Path (List.replicate n x) x w ∧ score w = n := by
    intro k
    induction k with
    | zero => exact ⟨[],.nil _,rfl⟩
    | succ k ih =>
      obtain ⟨w,p,e⟩ := ih
      rw [List.replicate_succ]
      exact ⟨.stay :: w,.act .stay p,by simp [score,Move.reward,e,Nat.add_comm]⟩
  obtain ⟨w,p,e⟩ := hl n
  refine le_antisymm ?_ (e.ge.trans p.le_best)
  obtain ⟨q,hq,h⟩ := best_attained (List.replicate n x) x
  have hb := hq.length_le
  rw [List.length_replicate] at hb
  have := decision_bound x q
  omega

theorem single_clock (x : ℤ) (t : ℝ≥0) :
    MeasurePreserving (fun ω : Slice => best (ω {x}) x) (clocks t) (poissonMeasure t) := by
  suffices h : MeasurePreserving (fun r : History => best r x)
      (historyLaw {x} t) (poissonMeasure t) from h.comp (clocks_in t {x})
  refine ⟨.of_discrete, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf .of_discrete, history_integral, poissonMeasure, lintegral_sum_measure]
  simp [singleton_history,best_replicate,weight,lintegral_smul_measure]

theorem poisson_first_moment (t : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure t) ∧
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure t) = t := by
  have h : HasSum (fun n : ℕ => exp (-(t : ℝ)) * (t : ℝ)^n / n.factorial * n) (t : ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero,mul_zero,sub_zero]
    convert (hasSum_one_poissonMeasure t).mul_right (t : ℝ) using 1
    · ext n
      rw [Nat.factorial_succ,pow_succ]
      push_cast
      field_simp
    · simp
  constructor
  · rw [integrable_poissonMeasure_iff]
    simpa using h.summable
  · rw [integral_poissonMeasure]
    exact h.tsum_eq

def mean (t : ℝ≥0) := ∫ ω, (seed 0 ω : ℝ) ∂clocks t

theorem seed_integrable (t : ℝ≥0) (x : ℤ) :
    Integrable (fun ω => (seed x ω : ℝ)) (clocks t) := by
  simpa using seed_pow_integrable t x 1

theorem mean_seed (t : ℝ≥0) (x : ℤ) :
    ∫ ω, (seed x ω : ℝ) ∂clocks t = mean t := by
  unfold mean
  have hf : Measurable (fun n : ℕ => (n : ℝ)) := .of_discrete
  rw [← integral_map (measurable_seed x).aemeasurable hf.aestronglyMeasurable,
    seed_stationary,integral_map (measurable_seed 0).aemeasurable hf.aestronglyMeasurable]

theorem mean_height (t : ℝ≥0) (x : ℤ) :
    ∫ ω, (height x ω : ℝ) ∂clocks t = mean t := by
  rw [height_reversal]
  exact (integral_preserving (reverse_clocks t) (f := fun ω => (seed x ω : ℝ)) (by fun_prop)).trans (mean_seed t x)

theorem mean_lower (t : ℝ≥0) : (t : ℝ) ≤ mean t := by
  have hp := single_clock 0 t
  rw [← (poisson_first_moment t).2, ← integral_preserving hp (f := (Nat.cast : ℕ → ℝ)) .of_discrete]
  apply integral_mono_ae (hp.integrable_comp_of_integrable (poisson_first_moment t).1)
    (seed_integrable t 0)
  filter_upwards [finite_depth t] with ω hw
  exact Nat.cast_le.mpr ((hw 0).le_seed _)

theorem seed_mgf_bound (t : ℝ≥0) (x : ℤ) {z : ℝ} (hz : 0 ≤ z) :
    ∫ ω, exp (z * seed x ω) ∂clocks t ≤ exp (branching z * t) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => (exp_pos _).le)
    (seed_exp_integrable t x hz).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (seed_exp_bound t x hz)).trans
    (ENNReal.toReal_ofReal (exp_pos _).le).le

theorem mean_upper (t : ℝ≥0) : mean t ≤ branching 1 * t := by
  let c := branching 1 * (t : ℝ)
  have hi := seed_integrable t 0
  have hu := seed_exp_integrable t 0 zero_le_one
  have h := integral_mono ((hi.sub (integrable_const c)).add (integrable_const 1))
    (hu.div_const (exp c)) (fun ω => show (seed 0 ω : ℝ) - c + 1 ≤ exp (1 * seed 0 ω) / exp c by
      rw [one_mul, ← exp_sub]
      exact add_one_le_exp _)
  change (∫ ω, (seed 0 ω : ℝ) - c + 1 ∂clocks t) ≤
    ∫ ω, exp (1 * seed 0 ω) / exp c ∂clocks t at h
  rw [integral_add (f := fun ω => (seed 0 ω : ℝ) - c) (hi.sub (integrable_const c)) (integrable_const 1),
    integral_sub hi (integrable_const c),integral_const,integral_const,integral_div] at h
  simp only [probReal_univ,one_smul] at h
  have hb := (div_le_one (exp_pos c)).mpr (seed_mgf_bound t 0 zero_le_one)
  change mean t ≤ c
  unfold mean
  linarith

end
end KPZ
