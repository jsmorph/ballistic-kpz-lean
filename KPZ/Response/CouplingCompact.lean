module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Transport

variable {X ι : Type} [MeasurableSpace X]

def couplings (μ ν : ProbabilityMeasure X) : Set (ProbabilityMeasure (X × X)) :=
  {ρ | (ρ : Measure (X × X)).fst = μ ∧ (ρ : Measure (X × X)).snd = ν}

def supported (A : Set (X × X)) : Set (ProbabilityMeasure (X × X)) :=
  {ρ | (ρ : Measure (X × X)) Aᶜ = 0}

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

theorem couplings_closed (μ ν : ProbabilityMeasure X) : IsClosed (couplings μ ν) := by
  have h : couplings μ ν =
      {ρ : ProbabilityMeasure (X × X) | ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = ν} := by
    ext ρ
    change ((ρ.map Prod.fst : Measure X) = ↑μ ∧ (ρ.map Prod.snd : Measure X) = ↑ν) ↔ _
    exact and_congr ProbabilityMeasure.toMeasure_injective.eq_iff
      ProbabilityMeasure.toMeasure_injective.eq_iff
  rw [h,Set.ofPred_and]
  exact (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).inter
    (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const)

theorem couplings_compact (μ ν : ProbabilityMeasure X) : IsCompact (couplings μ ν) := by
  rw [← (couplings_closed μ ν).closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk
  · refine (isTightMeasureSet_singleton (μ := (μ : Measure X))).subset ?_
    rintro _ ⟨_,⟨ρ,hρ,rfl⟩,rfl⟩
    exact hρ.1
  · refine (isTightMeasureSet_singleton (μ := (ν : Measure X))).subset ?_
    rintro _ ⟨_,⟨ρ,hρ,rfl⟩,rfl⟩
    exact hρ.2

theorem supported_closed {A : Set (X × X)} (hA : IsClosed A) : IsClosed (supported A) := by
  refine isClosed_of_closure_subset fun ρ hρ => ?_
  have : NeBot (𝓝[supported A] ρ) := mem_closure_iff_nhdsWithin_neBot.mp hρ
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (show Tendsto id (𝓝[supported A] ρ) (𝓝 ρ) from nhdsWithin_le_nhds) hA.isOpen_compl
  have hz : (fun q : ProbabilityMeasure (X × X) => (q : Measure (X × X)) Aᶜ) =ᶠ[𝓝[supported A] ρ]
      fun _ => 0 := eventuallyEq_of_mem self_mem_nhdsWithin fun _ h => h
  simp only [id_eq] at h
  rw [liminf_congr hz,liminf_const] at h
  exact le_antisymm h bot_le

/-- Closed constraints admit a coupling if each finite collection does.
Countability is only needed to take all the constraints almost surely. -/
theorem compactness [Countable ι] {μ ν : ProbabilityMeasure X} {A : ι → Set (X × X)}
    (ha : ∀ i, IsClosed (A i))
    (h : ∀ I : Finset ι, ∃ ρ ∈ couplings μ ν, ∀ᵐ p ∂(ρ : Measure (X × X)), ∀ i ∈ I, p ∈ A i) :
    ∃ ρ ∈ couplings μ ν, ∀ᵐ p ∂(ρ : Measure (X × X)), ∀ i, p ∈ A i := by
  have hI (I : Finset ι) : ((couplings μ ν) ∩ ⋂ i ∈ I, supported (A i)).Nonempty := by
    obtain ⟨ρ,hρ,h₁⟩ := h I
    refine ⟨ρ,hρ,Set.mem_iInter₂.mpr fun i hi => ?_⟩
    exact ae_iff.mp (h₁.mono fun _ hp => hp i hi)
  obtain ⟨ρ,hρ,h₂⟩ := (couplings_compact μ ν).inter_iInter_nonempty
    (fun i => supported (A i)) (fun i => supported_closed (ha i)) hI
  exact ⟨ρ,hρ,ae_all_iff.mpr fun i => ae_iff.mpr (Set.mem_iInter.mp h₂ i)⟩

end Transport

end Response

end
end KPZ
