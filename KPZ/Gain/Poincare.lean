module

public import CurvatureVariance
public import CurvatureVariance.Infra.Entropy.Martingale

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open CurvatureVariance.Infra.Entropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))

abbrev diff (i : ι) (f : (∀ i, X i) → ℝ) :=
  CurvatureVariance.coordDiff μ i f

def influences (f : (∀ i, X i) → ℝ) : ℝ :=
  ∑ i, (∫ x, |diff μ i f x| ∂Measure.pi μ) ^ 2

def energy (f : (∀ i, X i) → ℝ) : ℝ :=
  ∑ i, ∫ x, diff μ i f x ^ 2 ∂Measure.pi μ

theorem energy_nonneg (f : (∀ i, X i) → ℝ) : 0 ≤ energy μ f :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem memLp_two_on_finite {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] {ν : Measure Ω} [IsFiniteMeasure ν] (f : Ω → ℝ) :
    MemLp f 2 ν :=
  (memLp_two_iff_integrable_sq (measurable_of_finite f).aestronglyMeasurable).2
    Integrable.of_finite

variable [∀ i, Fintype (X i)] [∀ i, MeasurableSingletonClass (X i)]
  [∀ i, IsProbabilityMeasure (μ i)]

theorem influences_pos {f : (∀ i, X i) → ℝ} (h : 0 < variance f (Measure.pi μ)) :
    0 < influences μ f := by
  unfold influences
  rw [← Measure.infinitePi_eq_pi] at h ⊢
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have hm := measurable_of_finite f
  have hf := memLp_two_on_finite (ν := Measure.infinitePi μ) f
  by_contra! hz
  apply h.ne'
  apply (hasSum_integral_sq_increment e hm hf).unique
  refine (hasSum_zero (α := ℝ) (β := ℕ)).congr_fun fun n => ?_
  by_cases hex : ∃ i, e i = n
  · obtain ⟨i, hi⟩ := hex
    have hi0 := ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      (le_antisymm hz (Finset.sum_nonneg fun _ _ => sq_nonneg _)) i (Finset.mem_univ _))
    have hi' := integral_abs_increment_le he hi hm hf
    have hi'' := le_antisymm (hi'.trans_eq (sq_eq_zero_iff.mp hi0))
      (integral_nonneg fun _ => abs_nonneg _)
    have ha := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => abs_nonneg _) Integrable.of_finite).mp hi''
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ha] with x hx
    exact sq_eq_zero_iff.mpr (abs_eq_zero.mp hx)
  · push Not at hex
    simp only [increment_eq_zero hex, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]

theorem variance_bound {α k : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (ha : ∀ i (x : X i), μ i {x} = 0 ∨ ENNReal.ofReal α ≤ μ i {x})
    (hk : 0 < k) (f : (∀ i, X i) → ℝ) :
    variance f (Measure.pi μ) ≤ exp k * influences μ f + (4 / α) * energy μ f / k := by
  by_cases hv : variance f (Measure.pi μ) ≤ exp k * influences μ f
  · exact hv.trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (by positivity) (energy_nonneg μ f)) hk.le))
  have hI : 0 ≤ influences μ f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv' := lt_of_not_ge hv
  have hV := lt_of_le_of_lt (mul_nonneg (exp_pos k).le hI) hv'
  have hD := influences_pos μ hV
  have hlog := (le_log_iff_exp_le (div_pos hV hD)).2 ((le_div_iff₀ hD).2 hv'.le)
  have h := variance_mul_log_le_of_atoms μ hα hα' ha (measurable_of_finite f)
    (memLp_two_on_finite f) (hasSum_fintype _).summable
  simp only [Measure.infinitePi_eq_pi, tsum_fintype] at h
  apply le_add_of_nonneg_of_le (mul_nonneg (exp_pos k).le hI)
  exact (le_div_iff₀ hk).2 ((mul_le_mul_of_nonneg_left hlog hV.le).trans h)

end
end KPZ.Gain
