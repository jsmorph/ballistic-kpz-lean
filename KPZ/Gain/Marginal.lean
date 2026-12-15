module

public import KPZ.Gain.OneSided

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open CurvatureVariance.Infra.Entropy

variable {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {F : (∀ i, X i) → ℝ}

theorem deviation_le (hm : Measurable F) (hf : MemLp F 2 (Measure.infinitePi μ)) (s : Set I) :
    (∫ x, |F x - integrateOut μ s F x| ∂Measure.infinitePi μ) ≤
      2 * ∫ p, rise F s p ∂double μ := by
  have hi : Integrable (fun p => |change F s p|) (double μ) :=
    ((change_memLp hf s).integrable one_le_two).abs
  rw [← abs_change hm hf, double, integral_prod _ hi]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    hi.integral_prod_left ?_
  filter_upwards [ae_integrable_splice (T := s) (hf.integrable one_le_two)] with x hx
  simp only [change, fresh, integrateOut]
  rw [abs_sub_comm]
  have he := abs_integral_le_integral_abs
    (μ := Measure.infinitePi μ) (f := fun y => F (splice s x y) - F x)
  rw [integral_sub hx (integrable_const _), integral_const, probReal_univ, one_smul] at he
  exact he

theorem marginal_le (hm : Measurable F) (hf : MemLp F 2 (Measure.infinitePi μ)) (s t : Set I) :
    (∫ x, |integrateOut μ s F x - integrateOut μ (s ∪ t) F x| ∂Measure.infinitePi μ) ≤
      2 * ∫ p, rise F t p ∂double μ := by
  have hi := hf.integrable one_le_two
  have hj := integrable_integrateOut (T := t) hi
  have hk : Integrable (fun x => F x - integrateOut μ t F x) (Measure.infinitePi μ) := hi.sub hj
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    ((integral_abs_integrateOut_le (T := s) hk).trans (deviation_le hm hf t))
  filter_upwards [integrateOut_integrateOut (S := s) (T := t) hi,
    integrateOut_sub_ae (T := s) hi hj] with x hx hy
  rw [Set.union_comm] at hx
  exact congrArg abs ((congrArg (integrateOut μ s F x - ·) hx.symm).trans hy.symm)

theorem loss_rows {J : Type*} [Fintype J] (hm : Measurable F)
    (hf : MemLp F 2 (Measure.infinitePi μ)) (r : I → J) (s : Set I) :
    loss μ F s ≤ ∑ j, ∫ p, rise F (s ∩ r ⁻¹' {j}) p ^ 2 ∂double μ := by
  have hs : s ⊆ ⋃ j ∈ (Finset.univ : Finset J), s ∩ r ⁻¹' {j} := by
    intro i hi
    exact Set.mem_iUnion₂.mpr ⟨r i, Finset.mem_univ _, hi, rfl⟩
  simp_rw [← loss_rise hm hf]
  exact (loss_mono hf hs).trans (loss_cover hf (fun j => s ∩ r ⁻¹' {j}) Finset.univ)

end
end KPZ.Gain
