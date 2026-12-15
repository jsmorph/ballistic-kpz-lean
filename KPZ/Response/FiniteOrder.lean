module

public import KPZ.Response.LiftCoupling
public import MathlibExt.Probability.StrassenCoupling

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open scoped ENNReal

namespace Transport

variable {X P : Type} [MeasurableSpace X] [MeasurableSpace P] [Fintype P]
  [DiscreteMeasurableSpace P] {μ ν : ProbabilityMeasure X} {f : X → P}

private def atom (μ : ProbabilityMeasure X) (f : X → P) (i : P) :=
  (μ : Measure X).real (f ⁻¹' {i})

omit [Fintype P] in
private theorem sum_atoms (μ : ProbabilityMeasure X) (hf : Measurable f) (U : Finset P) :
    ∑ i ∈ U, atom μ f i = (μ : Measure X).real (f ⁻¹' ↑U) := by
  have h := sum_measure_singleton (μ := (μ : Measure X).map f) (s := U)
  have hm (A : Set P) : MeasurableSet A := .of_discrete
  simp only [Measure.map_apply hf (hm _)] at h
  rw [Measure.real_def,← h,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rfl

/-- Lift the ATLAS finite-poset coupling matrix to the original samples by
independent conditional laws on each pair of fibers. -/
theorem finite_order [PartialOrder P] (hf : Measurable f)
    (h : ∀ U : Set P, IsUpperSet U →
      (μ : Measure X).real (f ⁻¹' U) ≤ (ν : Measure X).real (f ⁻¹' U)) :
    ∃ ρ ∈ couplings μ ν, ∀ᵐ z ∂(ρ : Measure (X × X)), f z.1 ≤ f z.2 := by
  have hh : ∑ i, atom μ f i = ∑ i, atom ν f i := by
    simp [sum_atoms _ hf]
  obtain ⟨γ,hγ,hr,hc,hs⟩ :=
    (MathlibExt.Probability.StrassenCouplingWanted.forall_isUpperSet_sum_le_iff_exists_coupling
      (atom μ f) (atom ν f) (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg) hh).mp
        (fun U hU => by
          rw [sum_atoms _ hf,sum_atoms _ hf]
          exact h U (fun _ _ hxy hx => hU hx hxy))
  let w := fun i j => ENNReal.ofReal (γ i j)
  have h₁ (i) : ∑ j, w i j = (μ : Measure X) (f ⁻¹' {i}) := by
    unfold w
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hγ i j),hr,atom,ofReal_measureReal]
  have h₂ (j) : ∑ i, w i j = (ν : Measure X) (f ⁻¹' {j}) := by
    unfold w
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hγ i j),hc,atom,ofReal_measureReal]
  let m := joint (μ : Measure X) (ν : Measure X) f w
  have hm : m.fst = μ := joint_fst hf h₁
  have hm' : IsProbabilityMeasure m := ⟨by rw [← Measure.fst_univ,hm,measure_univ]⟩
  exact ⟨⟨m,hm'⟩,⟨hm,joint_snd hf h₂⟩,joint_support hf h₁ h₂ (fun i j hij => by
    rw [show w i j = ENNReal.ofReal (γ i j) from rfl,hs _ _ hij,ENNReal.ofReal_zero])⟩

end Transport

end Response

end
end KPZ
