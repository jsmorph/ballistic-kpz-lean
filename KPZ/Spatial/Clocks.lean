module

public import KPZ.Spatial.Matching
public import KPZ.Spatial.Basic
public import KPZ.Independence

@[expose] public section

namespace KPZ.Spatial

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open Drift Intrinsic
variable {σ : LineLaw} {ν : FieldLaw} {τ : Time} {ι : Type} [Fintype ι]
open Intervals ProbabilityTheory
abbrev Timelines (ι : Type) := Timeline × (ι → Timeline)

def history (s : ℝ≥0) (η : Timeline) := η (-(s:ℝ),0)

theorem match_clocks (s : ℝ≥0) (B : ι → Box)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ P : ProbabilityMeasure (Timelines ι),
      MeasurePreserving Prod.fst (P : Measure (Timelines ι)) process ∧
      MeasurePreserving Prod.snd (P : Measure (Timelines ι)) (Measure.pi fun _ => process) ∧
      ∀ᵐ p ∂(P : Measure (Timelines ι)), ∀ i, history s p.1 (B i) = history s (p.2 i) (B i) := by
  let f (η : Timeline) (i : ι) := history s η (B i)
  let g (η : ι → Timeline) (i : ι) := history s (η i) (B i)
  let Q := Measure.pi fun i => historyLaw (B i) s
  have hf : MeasurePreserving f process Q := by
    have hm : Measurable (fun ω : Slice => fun i => ω (B i)) :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have he : MeasurePreserving (fun ω : Slice => fun i => ω (B i)) (clocks s) Q := by
      refine ⟨hm,?_⟩
      rw [(clocks_iIndep B hB s).map_fun_eq_pi_map
        (fun i => (measurable_pi_apply (B i)).aemeasurable)]
      simp_rw [(clocks_in s _).map_eq]
      rfl
    exact he.comp (past_clock s)
  have hg : MeasurePreserving g (Measure.pi fun _ => process) Q :=
    measurePreserving_pi _ _ (f := fun i η => history s η (B i))
      (fun i => (clocks_in s (B i)).comp (past_clock s))
  obtain ⟨P,h₁,h₂,h₃⟩ := match_observations hf.measurable hg.measurable
    (hf.map_eq.trans hg.map_eq.symm)
  exact ⟨P,h₁,h₂,h₃.mono fun _ he i => congrFun he i⟩

def family (F : Timeline → Passage) : Timelines ι → Family ι :=
  Prod.map F (fun η i => F (η i))

omit [Fintype ι] in
@[fun_prop] theorem measurable_family {F : Timeline → Passage} (hf : Measurable F) :
    Measurable (family (ι := ι) F) :=
  (hf.comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun i => hf.comp ((measurable_pi_apply i).comp measurable_snd))

omit [Fintype ι] in
theorem family_fst {F : Timeline → Passage} {P : ProbabilityMeasure (Timelines ι)}
    (hf : MeasurePreserving F process ν)
    (h₁ : MeasurePreserving Prod.fst (P : Measure (Timelines ι)) process) :
    MeasurePreserving Prod.fst (P.map (family F) : Measure (Family ι)) ν := by
  refine ⟨measurable_fst,?_⟩
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_fst (measurable_family hf.measurable)]
  exact (hf.comp h₁).map_eq

theorem family_snd {F : Timeline → Passage} {P : ProbabilityMeasure (Timelines ι)}
    (hf : MeasurePreserving F process ν)
    (h₂ : MeasurePreserving Prod.snd (P : Measure (Timelines ι)) (Measure.pi fun _ => process)) :
    MeasurePreserving Prod.snd (P.map (family F) : Measure (Family ι))
      (Measure.pi fun _ => (ν : Measure Passage)) := by
  refine ⟨measurable_snd,?_⟩
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_snd (measurable_family hf.measurable)]
  exact ((measurePreserving_pi _ _ (f := fun _ => F) (fun _ => hf)).comp h₂).map_eq

end
end KPZ.Spatial
