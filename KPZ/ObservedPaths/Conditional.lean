module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import KPZ.ObservedPaths.ComparisonLaw

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

theorem conditional {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {R : X → Y} {E : Set X} {f : Y → ℝ≥0∞}
    (hR : Measurable R) (hE : MeasurableSet E) (hf : Measurable f)
    (h : ∀ H : Set Y, MeasurableSet H →
      μ (E ∩ R ⁻¹' H) ≤ ∫⁻ x in R ⁻¹' H, f (R x) ∂μ) :
    condLExp (MeasurableSpace.comap R inferInstance) μ (E.indicator 1) ≤ᵐ[μ] f ∘ R := by
  have h' : Measurable[MeasurableSpace.comap R inferInstance] R := Measurable.of_comap_le le_rfl
  apply ae_le_of_ae_le_trim (hm := hR.comap_le)
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_condLExp _ _ _)
  intro s hs _
  rw [setLIntegral_condLExp_trim hR.comap_le _ _ hs,
    setLIntegral_trim hR.comap_le (hf.comp h') hs,lintegral_indicator_one hE,
    Measure.restrict_apply hE]
  obtain ⟨H,hH,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  exact h H hH

variable {G F : Finset (Cut N)} {L : (G → ℤ) → ℕ → Prop}
  {H : Set (Observation N)} {D : Observation N → (G → ℤ) → ℕ → Prop}

def fresh (G : Finset (Cut N)) (L : (G → ℤ) → ℕ → Prop) :=
  process {ξ | Ordinary G L ξ}

theorem measurable_fresh {X : Type*} [MeasurableSpace X] {T : X → (G → ℤ) → ℕ → Prop}
    (h : ∀ z k, MeasurableSet {a | T a z k}) : Measurable (fun a => fresh G (T a)) :=
  measurable_measure_prodMk_left (ν := process)
    (measurable_ordinary (D := fun a : X × Timeline => T a.1) measurable_snd
      (fun z k => measurable_fst (h z k)))

theorem integrated (J : Prices) (hH : MeasurableSet H)
    (hD : ∀ z k, MeasurableSet {a | D a z k}) (hm : ∀ a z, Monotone (D a z)) :
    process {ξ | Avoiding J G (D (record J N ξ)) ξ ∧ record J N ξ ∈ H} ≤
      ∫⁻ ξ in record J N ⁻¹' H, fresh G (D (record J N ξ)) ∂process := by
  apply (comparison J hH hD hm).trans
  have hr := measurable_record J N
  have hp : MeasurableSet {p : Timeline × Timeline | Ordinary G (D (record J N p.1)) p.2 ∧
      record J N p.1 ∈ H} := by
    rw [Set.ofPred_and]
    exact (measurable_ordinary (D := fun p : Timeline × Timeline => D (record J N p.1))
      measurable_snd (fun z k => measurable_fst (hr (hD z k)))).inter (measurable_fst (hr hH))
  rw [Measure.prod_apply hp,← lintegral_indicator (hr hH)]
  apply lintegral_mono
  intro ξ
  by_cases hh : record J N ξ ∈ H
  · rw [Set.indicator_of_mem (show ξ ∈ _ from hh)]
    exact measure_mono (fun _ hx => hx.1)
  have he : Prod.mk ξ ⁻¹' {p : Timeline × Timeline | Ordinary G (D (record J N p.1)) p.2 ∧
      record J N p.1 ∈ H} = ∅ := Set.eq_empty_of_forall_notMem fun _ hx => hh hx.2
  simp only [he,measure_empty]
  exact bot_le

theorem conditional_comparison (J : Prices) (hD : ∀ z k, MeasurableSet {a | D a z k})
    (hm : ∀ a z, Monotone (D a z)) :
    condLExp (MeasurableSpace.comap (record J N) inferInstance) process
      ({ξ | Avoiding J G (D (record J N ξ)) ξ}.indicator 1) ≤ᵐ[process]
        fun ξ => fresh G (D (record J N ξ)) :=
  conditional (measurable_record _ _) (measurable_avoiding J
    (D := fun ξ => D (record J N ξ)) measurable_id fun z k => measurable_record J N (hD z k))
    (measurable_fresh hD) (fun _ hH => integrated J hH hD hm)

end
end KPZ.ObservedPaths
