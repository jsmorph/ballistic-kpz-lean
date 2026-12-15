module

public import KPZ.Unpinned.Bounds

@[expose] public section

namespace KPZ.Unpinned

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}

open Comparison.Endpoint Set Spatial

variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {R ε : ℝ} {A : ℝ≥0}

def Coupled (σ : LineLaw) (ν : FieldLaw) (U : Time → Pair → Line)
    (V : Time → Pair → ℝ → ℝ → ℝ) (ext : Set ℝ → ℝ) (A : ℝ≥0)
    (τ : Time) (R : ℝ) (a b : ι → ℝ) (ε : ℝ) : Prop :=
  ∃ P : ProbabilityMeasure (Family ι),
    MeasurePreserving Prod.fst (P : Measure (Family ι)) ν ∧
    MeasurePreserving Prod.snd (P : Measure (Family ι)) (Measure.pi fun _ => (ν : Measure Passage)) ∧
    Except (σ.prod P : Measure (Line × Family ι)) ε
      (fun w => ∀ g : Line, LipschitzWith A g → ∀ i, ∀ y ∈ Icc (a i) (b i),
        U τ (w.1+g,w.2.1) y =
          ext (V τ (w.1+g,w.2.2 i) y '' enlarged τ R (a i) (b i)))

def Local (σ : LineLaw) (ν : FieldLaw) (U : Time → Pair → Line)
    (V : Time → Pair → ℝ → ℝ → ℝ) (ext : Set ℝ → ℝ) : Prop :=
  ∀ A T : ℝ≥0, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ τ : Time, τ.val ≤ T → ∀ M R : ℝ, 1 ≤ M → 1 ≤ R →
    ∀ (ι : Type) [Fintype ι] (a b : ι → ℝ),
      (∀ i, a i ≤ b i) → (∀ i, b i ≤ a i + M*canonicalWidth τ) → Separated τ R a b →
      Coupled σ ν U V ext A τ R a b (C * Fintype.card ι * (M+1) * exp (-c*R^c))

omit [Fintype ι] in
def turn (τ : Time) : Family ι → Family ι :=
  Prod.map (transpose τ) (fun v i => transpose τ (v i))

omit [Fintype ι] in
@[fun_prop] theorem measurable_turn (τ : Time) : Measurable (turn (ι := ι) τ) := by
  have hm : Measurable (transpose τ) := by
    unfold transpose Laws.reverseField shiftField
    fun_prop
  exact (hm.comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun i => hm.comp ((measurable_pi_apply i).comp measurable_snd))

omit [Fintype ι] in
theorem turn_law (τ : Time) (P : ProbabilityMeasure (Family ι)) :
    MeasurePreserving (turn τ) (P.map (turn τ) : Measure (Family ι)) P := by
  refine ⟨measurable_turn _,?_⟩
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (measurable_turn _) (measurable_turn _)]
  have ht : (turn (ι := ι) τ) ∘ turn τ = id := by
    ext v <;> simp [turn]
  rw [ht,Measure.map_id]

theorem Coupled.reversed (h : Normalized σ ν) (hR : 1 ≤ R)
    (hc : Coupled σ ν Profiles.evolve offer sSup A τ R a b ε) :
    Coupled σ ν reverse reverseOffer sInf A τ R a b ε := by
  obtain ⟨P,h₁,h₂,he⟩ := hc
  have ht := transpose_law h τ
  refine ⟨P.map (turn τ),⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_fst (measurable_turn _)]
    exact (ht.comp h₁).map_eq
  · rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_snd (measurable_turn _)]
    exact ((measurePreserving_pi _ _ (f := fun _ => transpose τ) (fun _ => ht)).comp h₂).map_eq
  apply (he.pull ((Flat.neg_law h.brownian).prod (turn_law τ P))).imp
  intro w hw g hg i y hy
  let S := enlarged τ R (a i) (b i)
  have hS : y ∈ S := by
    have hw := canonicalWidth_pos τ
    have hr : 0 ≤ R*canonicalWidth τ := by positivity
    exact ⟨(sub_le_self _ hr).trans hy.1,hy.2.trans (le_add_of_nonneg_right hr)⟩
  let v : Pair := (w.1+g,w.2.2 i)
  have hb : BddAbove (offer τ (flipped τ v) y '' S) :=
    (isCompact_Icc.image (show Continuous (offer τ (flipped τ v) y) from
      continuous_offer continuous_const continuous_const continuous_const continuous_id)).bddAbove
  rw [infimum ⟨y,hS⟩ hb]
  have hj := hw (-g) hg.neg i y hy
  change -Profiles.evolve τ (-(w.1+g),transpose τ w.2.1) y =
    -sSup (offer τ (-(w.1+g),transpose τ (w.2.2 i)) y '' S)
  rw [neg_add]
  exact congrArg Neg.neg hj

end
end KPZ.Unpinned
