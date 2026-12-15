module

public import KPZ.Gain.Letters

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open CurvatureVariance.Infra.Entropy

variable {B H : Type*} {X : B ⊕ H → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

variable [Fintype B] [Fintype H] [∀ b, Fintype (X (.inl b))]
  [∀ b, MeasurableSingletonClass (X (.inl b))]
variable [DecidableEq B] {F : (∀ i, X i) → ℝ}

theorem composition (hf : Integrable F (Measure.infinitePi μ)) (s t : Finset B) :
    erase (alphabet μ) t (average μ s F) ∘ letters =ᵐ[Measure.infinitePi μ]
      integrateOut μ (hide (s ∪ t)) F := by
  rw [erase_letters, average_letters, hide_union]
  exact integrateOut_integrateOut hf

theorem variance_erased (hf : Integrable F (Measure.infinitePi μ)) (s t : Finset B) :
    variance (erase (alphabet μ) t (average μ s F)) (Measure.pi (alphabet μ)) =
      variance (integrateOut μ (hide (s ∪ t)) F) (Measure.infinitePi μ) := by
  refine Eq.trans ?_ (variance_congr (composition μ hf s t))
  rw [← variance_map (measurable_of_finite _).aemeasurable
    (letters_law μ).measurable.aemeasurable, (letters_law μ).map_eq]

theorem diff_average (hf : Integrable F (Measure.infinitePi μ)) (s : Finset B) (b : B) :
    diff (alphabet μ) b (average μ s F) ∘ letters =ᵐ[Measure.infinitePi μ]
      fun x => integrateOut μ (hide s) F x - integrateOut μ (hide (insert b s)) F x := by
  have he := composition μ hf s {b}
  rw [Finset.union_comm, Finset.singleton_union] at he
  have heq : coordAvg (alphabet μ) b (average μ s F) =
      erase (alphabet μ) {b} (average μ s F) := by
    rw [coordAvg_eq_integrateOut b (measurable_of_finite _)]
    simp only [erase, Finset.coe_singleton]
  rw [← heq] at he
  filter_upwards [he] with x hx
  exact congrArg₂ (· - ·) (congrFun (average_letters μ s F) x) hx

theorem influence_one (hm : Measurable F) (hf : MemLp F 2 (Measure.infinitePi μ))
    (s : Finset B) (b : B) :
    (∫ u, |diff (alphabet μ) b (average μ s F) u| ∂Measure.pi (alphabet μ)) ≤
      if b ∈ s then 0 else 2 * ∫ p, rise F {Sum.inl b} p ∂double μ := by
  rw [← integral_preserving (letters_law μ) (measurable_of_finite _)]
  have he := diff_average μ (hf.integrable one_le_two) s b
  simp only [Function.comp_def] at he
  rw [integral_congr_ae (he.mono fun _ h => congrArg abs h)]
  split
  · next hb => simp [Finset.insert_eq_of_mem hb]
  · rw [hide_insert]
    exact marginal_le hm hf _ _

end
end KPZ.Gain
