module

public import KPZ.ReferenceCompact.Tight
public import KPZ.Response.Condition
public import MathlibExt.Probability.SkorokhodRepresentation

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}

abbrev Draw := (ℕ → Environment) × Passage

structure Joint (κ : ℕ → ℕ) (Q : FieldLaw) (γ : ProbabilityMeasure Draw) : Prop where
  diverges : Tendsto κ atTop atTop
  lattice : ∀ n, MeasurePreserving (fun w => w.1 n) (γ : Measure Draw) field
  landscape : MeasurePreserving Prod.snd (γ : Measure Draw) Q
  limit : ∀ᵐ w ∂(γ : Measure Draw),
    Tendsto (fun j => sample (κ j) (w.1 (κ j))) atTop (𝓝 w.2)

theorem lift {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Passage}
    (h : MeasurePreserving f μ (law n)) :
    ∃ g : Ω × unitInterval → Environment,
      MeasurePreserving g (μ.prod volume) field ∧
      ∀ᵐ w ∂μ.prod (volume : Measure unitInterval), sample n (g w) = f w.1 := by
  let ρ := field.map (fun z => (sample n z,z))
  obtain ⟨F,hF⟩ := Response.Transport.realization ρ
  have he : ρ.fst = (law n : Measure Passage) :=
    Measure.fst_map_prodMk (measurable_sample _) measurable_id
  rw [he] at hF
  let g (w : Ω × unitInterval) := F (f w.1,w.2)
  have hm : MeasurePreserving (fun w : Ω × unitInterval => (f w.1,g w))
      (μ.prod volume) ρ := hF.comp (h.prod (MeasurePreserving.id _))
  have hs : MeasurePreserving Prod.snd ρ field :=
    ⟨measurable_snd,(Measure.snd_map_prodMk (measurable_sample _) measurable_id).trans Measure.map_id⟩
  suffices hp : ∀ᵐ v ∂ρ, sample n v.2 = v.1 from ⟨g,hs.comp hm,hm.quasiMeasurePreserving.ae hp⟩
  exact ae_map_iff ((measurable_sample _).prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun ((measurable_sample _).comp measurable_snd) measurable_fst)
    |>.mpr (Eventually.of_forall fun _ => rfl)

theorem Converges.joint (h : Converges κ Q) (hκ : StrictMono κ) :
    ∃ γ, Joint κ Q γ := by
  obtain ⟨Y,Y₀,hY,h₀,hY',h₀',he⟩ :=
    MathlibExt.Probability.SkorokhodRepresentationWanted.skorokhod_representation
      (fun j => law (κ j)) Q h.2
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp [μ,Real.volume_Icc]
  let ρ := μ.prod (volume : Measure unitInterval)
  choose g hg ha using fun j => lift (n := κ j) (μ := μ) (f := Y j) ⟨hY j,hY' j⟩
  let H (w : ℝ × unitInterval) : Draw := (fun n => g (Function.invFun κ n) w,Y₀ w.1)
  have hm : Measurable H :=
    (Measurable.of_eval (fun n => (hg (Function.invFun κ n)).measurable)).prodMk (h₀.comp measurable_fst)
  let γ : ProbabilityMeasure Draw := ⟨ρ.map H,
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance⟩
  have ht : MeasurePreserving H ρ γ := ⟨hm,rfl⟩
  have h₁ : MeasurePreserving Prod.fst ρ μ := measurePreserving_fst
  have h₂ : MeasurePreserving Y₀ μ Q := ⟨h₀,h₀'⟩
  refine ⟨γ,h.1,fun n => ⟨(measurable_pi_apply n).comp measurable_fst,?_⟩,
    ⟨measurable_snd,?_⟩,?_⟩
  · rw [← ht.map_eq,Measure.map_map (show Measurable (fun w : Draw => w.1 n) by fun_prop) hm]
    exact (hg _).map_eq
  · rw [← ht.map_eq,Measure.map_map measurable_snd hm]
    exact (h₂.comp h₁).map_eq
  have hall : ∀ᵐ w ∂ρ, ∀ j, sample (κ j) (g j w) = Y j w.1 := ae_all_iff.mpr ha
  rw [← ht.map_eq]
  apply (ae_map_iff hm.aemeasurable (measurableSet_tendsto_fun (l := atTop)
    (f := fun j w => sample (κ j) (w.1 (κ j)))
    (fun _ => by fun_prop) (measurable_snd (α := ℕ → Environment)))).mpr
  filter_upwards [hall,h₁.quasiMeasurePreserving.ae he] with w hw hlim
  change Tendsto (fun j => sample (κ j) (g (Function.invFun κ (κ j)) w)) atTop
    (𝓝 (Y₀ w.1))
  simp only [Function.leftInverse_invFun hκ.injective _,hw]
  exact hlim

end
end KPZ.ReferenceCompact
