module

public import KPZ.Reference.Pinned
public import KPZ.Flat.Products

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift
open Flat (readLine readLine_embedding)

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}

def readBoth : Flat.Images → Observations := Prod.map readLine readLine

theorem readBoth_embedding : MeasurableEmbedding readBoth :=
  readLine_embedding.prodMap readLine_embedding

def limitPair (τ : Time) (p : ℝ) :=
  readBoth ∘ Flat.along τ ∘ addDrift (linearDrift p)

@[fun_prop] theorem measurable_limitPair (τ : Time) (p : ℝ) : Measurable (limitPair τ p) :=
  readBoth_embedding.measurable.comp
    ((Flat.measurable_along _).comp (continuous_addDrift _).measurable)

def Joint (σ : LineLaw) (Q : FieldLaw) (τ : Time) (p : ℝ) :=
  ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
    TendstoInDistribution (fun n => observe τ.val (κ n)) atTop (limitPair τ p)
      (fun n => process (rate p (κ n))) (σ.prod Q : Measure Pair)

theorem Joint.identity (h : Joint σ Q τ p) {E : Type}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space (ProbabilityMeasure E)]
    {f g : Observations → E} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ n, IdentDistrib (f ∘ observe τ.val n) (g ∘ observe τ.val n)
      (process (rate p n)) (process (rate p n))) :
    IdentDistrib (f ∘ limitPair τ p) (g ∘ limitPair τ p)
      (σ.prod Q : Measure Pair) (σ.prod Q) := by
  obtain ⟨κ,_,h⟩ := h
  have h₁ := h.continuous_comp hf
  have h₂ := h.continuous_comp hg
  refine ⟨h₁.aemeasurable_limit,h₂.aemeasurable_limit,?_⟩
  have heq := tendsto_nhds_unique_of_eventuallyEq h₁.tendsto h₂.tendsto
    (Eventually.of_forall fun n => Subtype.ext (he (κ n)).map_eq)
  exact congrArg Subtype.val heq

theorem Joint.stationary (h : Joint σ Q τ p) :
    MeasurePreserving (TiltLaw.advance τ p) (σ.prod Q : Measure Pair) σ := by
  have hi := h.identity (continuous_recenter.comp continuous_snd)
    continuous_fst (fun n => increments_law (rate p n) τ.val n)
  let d (x : Points) := x - readLine (linearDrift p)
  have hd : Measurable d := measurable_id.sub measurable_const
  have hm := (hi.comp hd).map_eq
  have h₁ : d ∘ (recenter ∘ Prod.snd) ∘ limitPair τ p =
      readLine ∘ TiltLaw.advance τ p := by
    ext w q
    simp [d,limitPair,readBoth,readLine,Flat.along,recenter,TiltLaw.advance,TiltLaw.output]
  have h₂ : d ∘ Prod.fst ∘ limitPair τ p = readLine ∘ Prod.fst := by
    ext w q
    simp [d,limitPair,readBoth,readLine,Flat.along,addDrift]
  have hp : MeasurePreserving Prod.fst (σ.prod Q : Measure Pair) σ := measurePreserving_fst
  rw [h₁,h₂,← Measure.map_map readLine_embedding.measurable (TiltLaw.measurable_advance τ p),
    ← Measure.map_map readLine_embedding.measurable measurable_fst,hp.map_eq] at hm
  exact ⟨TiltLaw.measurable_advance τ p,readLine_embedding.map_injective hm⟩

theorem Joint.reversal (h : Joint σ Q τ 0) (hb : Brownian.Law σ 2) :
    IdentDistrib (Flat.along τ) (Flat.pin ∘ Flat.against τ) (σ.prod Q : Measure Pair)
      (σ.prod Q) := by
  have hi := (h.identity continuous_id continuous_turn (pinned_law τ.val)).map_eq
  have h₁ : id ∘ limitPair τ 0 = readBoth ∘ Flat.along τ := by
    funext w
    simp [limitPair,addDrift]
  have h₂ : turn ∘ limitPair τ 0 =
      readBoth ∘ (Flat.pin ∘ Flat.against τ) ∘ Flat.sign := by
    ext w q <;>
      simp [turn,limitPair,readBoth,readLine,Flat.along,Flat.pin,Flat.against,Flat.back,
        Flat.sign,addDrift] <;> ring
  have hm := Flat.measurable_pin.comp (Flat.measurable_against τ)
  rw [h₁,h₂,← Measure.map_map readBoth_embedding.measurable (Flat.measurable_along τ),
    ← Measure.map_map readBoth_embedding.measurable (hm.comp Flat.measurable_sign),
    ← Measure.map_map hm Flat.measurable_sign,(Flat.sign_law hb Q).map_eq] at hi
  exact ⟨(Flat.measurable_along τ).aemeasurable,hm.aemeasurable,
    readBoth_embedding.map_injective hi⟩

theorem adjoint_of_joint (hb : Brownian.Law σ 2) (h : ∀ t, Joint σ Q t 0) :
    Flat.Adjoint σ Q := fun t => (h t).reversal hb

end
end KPZ.Reference
