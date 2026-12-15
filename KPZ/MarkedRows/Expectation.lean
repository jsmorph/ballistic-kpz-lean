module

public import KPZ.MarkedRows.Comparison

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Gain Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {s : ℝ≥0} {a b u v p A C D E K L U δ ε : ℝ}

namespace Coupling

variable {W : Coupling μ s n}

theorem expectation [IsProbabilityMeasure μ] {H : Ω → ℝ}
    (hH : Integrable H μ) (hH' : (∫ ω, H ω ∂μ) ≤ b*n)
    (h : ∀ᵐ ω ∂μ, (∑ i, W.increase i ω ^ 2) ≤
      n*u^2 + 4*C*(∑ i, W.indicator u i ω) + H ω) :
    (∑ i, ∫ ω, W.increase i ω ^ 2 ∂μ) ≤
      (u^2+b)*n + 4*C*∑ i, μ.real {ω | u < W.increase i ω} := by
  let V (ω : Ω) := ∑ i, W.indicator u i ω
  let P (ω : Ω) := n*u^2+4*C*V ω
  have hm (i) : MeasurableSet {ω | u < W.increase i ω} :=
    measurableSet_lt measurable_const (W.increase_measurable i)
  have hi (i) : Integrable (W.indicator u i) μ := (integrable_const (1:ℝ)).indicator (hm i)
  have hj : Integrable V μ := integrable_finsetSum _ (fun i _ => hi i)
  have hp : Integrable P μ := (integrable_const _).add (hj.const_mul _)
  have hf (i) : Integrable (fun ω => W.increase i ω^2) μ := by
    apply (hp.add hH).mono' ((W.increase_measurable i).pow_const 2).aestronglyMeasurable
    filter_upwards [h] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun j => W.increase j ω ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hω
  rw [← integral_finsetSum _ (fun i _ => hf i)]
  apply (integral_mono_ae (integrable_finsetSum _ (fun i _ => hf i)) (hp.add hH) h).trans
  simp only [Pi.add_apply]
  rw [integral_add hp hH]
  unfold P
  rw [integral_add (integrable_const _) (hj.const_mul _),integral_const_mul (4*C),integral_const,
    probReal_univ,one_smul]
  unfold V
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he (i) : (∫ ω, W.indicator u i ω ∂μ) = μ.real {ω | u < W.increase i ω} :=
    integral_indicator_one (hm i)
  simp_rw [he]
  linarith only [hH']

end Coupling

end
end KPZ.MarkedRows
