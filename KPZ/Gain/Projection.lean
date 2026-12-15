module

public import KPZ.Gain.Poincare

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open CurvatureVariance.Infra.Entropy

variable {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {F : (∀ i, X i) → ℝ}

theorem average_empty (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (F : (∀ i, X i) → ℝ) : integrateOut μ ∅ F = F := by
  funext x
  have hx (y : ∀ i, X i) : splice (∅ : Set I) x y = x :=
    funext fun _ => splice_apply_of_notMem (by simp)
  simp [integrateOut, hx]

def loss (μ : ∀ i, Measure (X i)) (F : (∀ i, X i) → ℝ) (s : Set I) :=
  variance F (Measure.infinitePi μ) - variance (integrateOut μ s F) (Measure.infinitePi μ)

theorem variance_averages {s t : Set I} (h : s ⊆ t) (hf : MemLp F 2 (Measure.infinitePi μ)) :
    variance (integrateOut μ s F) (Measure.infinitePi μ) -
      variance (integrateOut μ t F) (Measure.infinitePi μ) =
    ∫ x, (integrateOut μ s F x - integrateOut μ t F x)^2 ∂Measure.infinitePi μ := by
  rw [variance_eq_sub (memLp_integrateOut hf), variance_eq_sub (memLp_integrateOut hf),
    integral_sq_sub_integrateOut h hf]
  simp only [integral_integrateOut (hf.integrable one_le_two), Pi.pow_apply]
  ring

theorem loss_eq (hf : MemLp F 2 (Measure.infinitePi μ)) (s : Set I) :
    loss μ F s = ∫ x, (F x - integrateOut μ s F x)^2 ∂Measure.infinitePi μ := by
  simpa only [loss, average_empty] using variance_averages (Set.empty_subset s) hf

theorem loss_mono (hf : MemLp F 2 (Measure.infinitePi μ)) :
    Monotone (loss μ F) := by
  intro s t h
  exact sub_le_sub le_rfl (sub_nonneg.mp
    ((variance_averages h hf).symm ▸ (integral_nonneg fun _ => sq_nonneg _)))

theorem loss_union (hf : MemLp F 2 (Measure.infinitePi μ)) (s t : Set I) :
    loss μ F (s ∪ t) ≤ loss μ F s + loss μ F t := by
  have hi := hf.integrable one_le_two
  have h : variance (integrateOut μ s F) (Measure.infinitePi μ) -
      variance (integrateOut μ (s ∪ t) F) (Measure.infinitePi μ) ≤ loss μ F t := by
    rw [variance_averages Set.subset_union_left hf, loss_eq hf]
    have he := integral_sq_integrateOut_le (T := s) (hf.sub (memLp_integrateOut (T := t) hf))
    refine le_trans (le_of_eq (integral_congr_ae ?_)) he
    filter_upwards [integrateOut_integrateOut (S := s) (T := t) hi,
      integrateOut_sub_ae (T := s) hi (integrable_integrateOut (T := t) hi)] with x hx hy
    rw [Set.union_comm] at hx
    exact congrArg (· ^ 2) ((congrArg (integrateOut μ s F x - ·) hx.symm).trans hy.symm)
  unfold loss at h ⊢
  linarith only [h]

theorem loss_cover {J : Type*} (hf : MemLp F 2 (Measure.infinitePi μ)) (A : J → Set I)
    (s : Finset J) : loss μ F (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, loss μ F (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [loss, average_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (loss_union hf _ _).trans (add_le_add le_rfl ih)

end
end KPZ.Gain
