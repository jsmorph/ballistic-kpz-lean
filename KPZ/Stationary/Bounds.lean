module

public import KPZ.Stationary.Compare
public import KPZ.Panels.Events

@[expose] public section

namespace KPZ.Stationary

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {a b c d x y z v p q s t u ε δ C R : ℝ}

variable {m : ℕ}

def box (ξ b : Fin m → ℝ) := {f : Line | ∀ i, aligned (ξ i) (f (ξ i)) ≤ b i}

theorem measurable_box (ξ b : Fin m → ℝ) : MeasurableSet (box ξ b) := by
  have hm : Measurable (fun (f : Line) i => aligned (ξ i) (f (ξ i))) := by
    apply Measurable.of_eval
    intro i
    unfold aligned
    split
    · exact (ContinuousMap.measurable_eval _).neg
    · exact ContinuousMap.measurable_eval _
  exact hm (measurableSet_Iic (a := b))

theorem probability_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : ℕ → Ω → Line} (hU : ∀ n, MeasurePreserving (U n) μ ρ)
    (hV : ∀ n, MeasurePreserving (V n) μ ν)
    {S T : Set Line} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : ∀ᵐ w ∂μ, ∀ᶠ n in atTop, V n w ∈ T → U n w ∈ S) :
    (ν : Measure Line) T ≤ (ρ : Measure Line) S := by
  have hh := Panels.OnEvents.of_ae (P := fun n w => V n w ∈ T → U n w ∈ S) (μ := μ)
    (fun n => by
      simp only [imp_iff_not_or]
      exact (((hV n).measurable hT).compl.union ((hU n).measurable hS))) h
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (ν : Measure Line).real T ≤ (ρ : Measure Line).real S
  by_contra! hx
  obtain ⟨n,hn⟩ := (hh.measure (half_pos (sub_pos.mpr hx))).exists
  have hu := (hU n).measureReal_preimage hS.nullMeasurableSet
  have hv := (hV n).measureReal_preimage hT.nullMeasurableSet
  have hsub : V n ⁻¹' T ⊆ U n ⁻¹' S ∪ {w | ¬ (V n w ∈ T → U n w ∈ S)} := by
    intro w hw
    by_cases hs : U n w ∈ S
    · exact .inl hs
    exact .inr (fun hi => hs (hi hw))
  have hi := (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hu.le hn))
  linarith only [hi,hv,hx]

def Invariant (ρ : LineLaw) (Q : FieldLaw) (p : ℝ) :=
  ∀ τ : Time, MeasurePreserving (TiltLaw.advance τ p) (ρ.prod Q : Measure Pair) ρ

theorem bound (hn : Normalized σ Q) (hpq : p < q)
    (hf : Flat.Growth ρ) (hg : Flat.Growth ν) (hi : Invariant ρ Q p) (hj : Invariant ν Q q)
    (ξ b : Fin m → ℝ) :
    (ν : Measure Line) (box ξ b) ≤ (ρ : Measure Line) (box ξ (fun i => b i+(q-p)*|ξ i|)) := by
  obtain ⟨T,ht⟩ := compare hn hpq
  let μ := ((ρ.prod ν).prod Q : Measure ((Line × Line) × Passage))
  have hl : MeasurePreserving (fun w => (w.1.1,w.2)) μ (ρ.prod Q) :=
    measurePreserving_fst.prod (MeasurePreserving.id _)
  have hr : MeasurePreserving (fun w => (w.1.2,w.2)) μ (ν.prod Q) :=
    measurePreserving_snd.prod (MeasurePreserving.id _)
  have h₁ : MeasurePreserving Prod.fst μ (ρ.prod ν) := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd μ Q := measurePreserving_snd
  apply probability_le (fun n => (hi (T n)).comp hl) (fun n => (hj (T n)).comp hr)
    (measurable_box _ _) (measurable_box _ _)
  filter_upwards [h₁.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae hf),h₁.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae hg),h₂.quasiMeasurePreserving.ae
    (ae_all_iff.mpr (fun i => ht (ξ i)))] with w hw hw' hF
  filter_upwards [eventually_all.mpr (fun i => hF i (w.1.1+linearDrift p) (w.1.2+linearDrift q)
    (by simpa using hw) (by simpa using hw'))] with n h h₀ i
  have h₃ := h₀ i
  simp only [Function.comp_apply,TiltLaw.advance,TiltLaw.output,addDrift,ContinuousMap.sub_apply,
    linearDrift_apply,aligned_shift] at h₃ ⊢
  linarith only [h₃,h i]

end
end KPZ.Stationary
