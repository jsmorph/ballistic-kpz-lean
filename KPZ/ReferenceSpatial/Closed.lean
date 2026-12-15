module

public import KPZ.Spatial.Compact

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Comparison.Endpoint

variable {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  {J : Type} {P : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
  {G : J → X → Prop} {δ : ℝ}

theorem closed_finite (hp : Tendsto P atTop (𝓝 μ))
    (hc : ∀ i, IsClosed {x | G i x}) (s : Finset J)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      Except (P n : Measure X) (δ+ε) (fun x => ∀ i ∈ s, G i x)) :
    Except (μ : Measure X) δ (fun x => ∀ i ∈ s, G i x) := by
  have hs : IsClosed {x | ∀ i ∈ s, G i x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => hc i
  exact le_of_forall_pos_le_add (fun ε he => Spatial.closed_limit
    (P := fun _ : ℕ => fun x => ∀ i ∈ s, G i x) hp (t := fun _ => 0)
    tendsto_const_nhds (hs.preimage continuous_snd) (h ε he))

theorem closed_family (hp : Tendsto P atTop (𝓝 μ)) (hδ : 0 ≤ δ)
    (hc : ∀ i, IsClosed {x | G i x})
    (h : ∀ s : Finset J, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      Except (P n : Measure X) (δ+ε) (fun x => ∀ i ∈ s, G i x)) :
    Except (μ : Measure X) δ (fun x => ∀ i, G i x) := by
  let O := fun i => {x | G i x}ᶜ
  have ho (i) : IsOpen (O i) := (hc i).isOpen_compl
  have he : {x | ¬∀ i, G i x} = ⋃ i, O i := by ext; simp [O]
  rw [Comparison.Endpoint.Except,measureReal_def,← ENNReal.le_ofReal_iff_toReal_le
    (measure_ne_top _ _) hδ,he,(isOpen_iUnion ho).measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hh => iSup_le fun hk => ?_
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover O ho hh
  refine le_trans (measure_mono (t := {x | ¬∀ i ∈ s, G i x}) ?_)
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).mpr
      (closed_finite hp hc s (h s)))
  intro x hx hx'
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact hx (hx' i hi)

end
end KPZ.ReferenceSpatial
