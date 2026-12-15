module

public import KPZ.Landscape.Unique
public import KPZ.FlatProfile.Units

public section

namespace KPZ.Landscape

open MeasureTheory ProbabilityTheory Filter Topology
open Profiles Intrinsic Geodesics Drift KPZDirectedLandscape

variable {Q : FieldLaw}

theorem exponential (hQ : Laws.Limit Q) (ha : Reference.Approximation Q) :
    Tendsto ReferenceCompact.law atTop (𝓝 Q) := by
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨f,_,hkf⟩ := strictMono_subseq_of_tendsto_atTop hk
  have ht := ReferenceCompact.tight.subset (Set.range_comp_subset_range (k ∘ f) _)
  obtain ⟨P,g,hg,hP⟩ := FieldProbability.exists_subseq_tendsto_of_tight
    (fun i => ReferenceCompact.law (k (f i))) ht
  have hfg := hkf.comp hg
  have hv : ReferenceCompact.Converges ((k ∘ f) ∘ g) P := ⟨hfg.tendsto_atTop,hP⟩
  obtain ⟨hl,_,hb⟩ := ReferenceCompact.limit hv hfg
  rw [unique hl hb hQ ha] at hP
  exact ⟨f ∘ g,hP⟩

theorem convergence :
    ∃ Q : FieldLaw, IsDLLaw Q ∧ Laws.Limit Q ∧ QuadraticShape Q ∧
      Reference.Approximation Q ∧ Tendsto ReferenceCompact.law atTop (𝓝 Q) ∧
      Tendsto PointSource.deposition atTop (𝓝 Q) ∧
      TendstoInDistribution (fun n => FlatProfile.joint n (FlatProfile.width n)
        (FlatProfile.amplitude n)) atTop FlatProfile.limit
        (fun _ => Intervals.process) (Q : Measure Passage) := by
  obtain ⟨Q,h,hQ,hs,ha⟩ := ReferenceCompact.exists_directed_landscape
  have hp := deposition hQ ha
  exact ⟨Q,h,hQ,hs,ha,exponential hQ ha,hp,
    FlatProfile.joint_intrinsic (k := id) (P := Q) tendsto_id hp⟩

end KPZ.Landscape
