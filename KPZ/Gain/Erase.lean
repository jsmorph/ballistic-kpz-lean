module

public import KPZ.Gain.Projection

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open CurvatureVariance.Infra.Entropy

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

abbrev erase (s : Finset ι) (f : (∀ i, X i) → ℝ) :=
  integrateOut μ s f

variable (f : (∀ i, X i) → ℝ)

@[simp] theorem erase_empty : erase μ ∅ f = f :=
  by simpa only [erase, Finset.coe_empty] using average_empty μ f

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, MeasurableSingletonClass (X i)]

theorem diff_sq (s : Finset ι) (i : ι) :
    (∫ x, diff μ i (erase μ s f) x ^ 2 ∂Measure.pi μ) =
      variance (erase μ s f) (Measure.pi μ) -
      variance (erase μ (insert i s) f) (Measure.pi μ) := by
  rw [← Measure.infinitePi_eq_pi]
  have ha : coordAvg μ i (erase μ s f) =ᵐ[Measure.infinitePi μ] erase μ (insert i s) f := by
    rw [coordAvg_eq_integrateOut i (measurable_of_finite _)]
    unfold erase
    rw [Finset.coe_insert, ← Set.singleton_union, Set.union_comm]
    exact integrateOut_integrateOut Integrable.of_finite
  have hl : (↑s : Set ι) ⊆ ↑(insert i s) := by simp
  calc
    _ = ∫ x, (erase μ s f x - erase μ (insert i s) f x) ^ 2 ∂Measure.infinitePi μ := by
      refine integral_congr_ae ?_
      filter_upwards [ha] with x hx
      change (_ - coordAvg μ i (erase μ s f) x) ^ 2 = _
      rw [hx]
    _ = _ := (variance_averages hl (memLp_two_on_finite f)).symm

theorem diff_abs_le (s : Finset ι) (i : ι) :
    (∫ x, |diff μ i (erase μ s f) x| ∂Measure.pi μ) ≤
      ∫ x, |diff μ i f x| ∂Measure.pi μ := by
  rw [← Measure.infinitePi_eq_pi]
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (integral_abs_integrateOut_le (T := (s : Set ι)) Integrable.of_finite)
  have hm := coordAvg_integrateOut (μ := μ) (T := (s : Set ι)) i
    (measurable_of_finite f) Integrable.of_finite
  have hn := integrateOut_sub_ae (μ := μ) (T := (s : Set ι))
    (f := f) (h := coordAvg μ i f) Integrable.of_finite Integrable.of_finite
  filter_upwards [hm, hn] with x hx hy
  exact congrArg (fun z => |z|) ((congrArg (erase μ s f x - ·) hx).trans hy.symm)

theorem influences_le (s : Finset ι) :
    influences μ (erase μ s f) ≤ influences μ f :=
  Finset.sum_le_sum fun i _ => pow_le_pow_left₀
    (integral_nonneg fun _ => abs_nonneg _) (diff_abs_le μ f s i) 2

omit [DecidableEq ι] in
theorem variance_erase_le (s : Finset ι) :
    variance (erase μ s f) (Measure.pi μ) ≤ variance f (Measure.pi μ) := by
  rw [← Measure.infinitePi_eq_pi, variance_eq_sub (memLp_two_on_finite _),
    variance_eq_sub (memLp_two_on_finite _)]
  unfold erase
  simp only [integral_integrateOut Integrable.of_finite, Pi.pow_apply]
  exact sub_le_sub (integral_sq_integrateOut_le (memLp_two_on_finite _)) le_rfl

end
end KPZ.Gain
