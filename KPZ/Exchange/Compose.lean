module

public import KPZ.Exchange.Shift

@[expose] public section

namespace KPZ.Exchange

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ : LineLaw} {P Q R : FieldLaw} {n m : ℕ} {s t r : Time}
  {p q y x z u δ D : ℝ} {f g : Line} {F G : Passage} {w : Pair}

open Flat (Double)
open TiltLaw (advance more)
variable {h : ℝ} {v : Double}

open TiltLaw (remaining slice)

private theorem split (hp : Normalized σ P) (s t : Time) (p : ℝ) :
    ∀ᵐ w ∂(σ.prod P : Measure Pair), ∀ f : Line, Shift (w.1 + linearDrift p) f →
      Profiles.evolve t (Profiles.evolve s (f,w.2),remaining s t w.2) =
        Profiles.evolve (more s t) (f,w.2) := by
  have hl := TiltLaw.restart_localized hp.field (hp.stationary s p)
    ((Bracket.stable hp t).mono fun _ h => h.linear p)
  have hm : MeasurePreserving Prod.snd (σ.prod P : Measure Pair) P := measurePreserving_snd
  filter_upwards [hm.quasiMeasurePreserving.ae hp.field.geometry,
    Bracket.stable hp s,Bracket.stable hp (more s t),hl] with w hg hs ht hr f hf
  have hc := (shifted s p w).trans (hf.next (hs.linear p))
  have ha := Flat.compose_eq (w := (f,w.2)) (s := s) (t := t) hg
    (hf.stable (hs.linear p)) (hc.stable hr) (hf.stable (ht.linear p))
  simpa only [Flat.twice,Flat.firstTwo,Flat.along,TiltLaw.frame_evolve] using
    congrArg Prod.snd ha

theorem prefix_law (hq : Normalized σ Q) (P : FieldLaw) (s r t : Time) (p y : Fin n → ℝ) :
    IdentDistrib (blend (more s r) t p y) (inserted s r t p y)
      ((σ.prod Q).prod P : Measure Double)
      (((σ.prod Q).prod P).prod Q : Measure (Double × Passage)) := by
  let flip (v : Double × Passage) := ((v.1.1,v.2),v.1.2)
  have hf : MeasurePreserving flip
      (((σ.prod Q).prod Q).prod P : Measure (Double × Passage)) (((σ.prod Q).prod P).prod Q) :=
    Flat.flip_last _ _ _
  have hi := Flat.with_extra (P : Measure Passage) (Flat.measurable_firstTwo s r)
    (Flat.measurable_separateTwo s r) (Flat.firstTwo_law hq.field σ s r)
  have he := hi.comp ((measurable_inserted s r t p y).comp hf.measurable)
  have hh := Flat.via hf (measurable_inserted s r t p y)
  refine (IdentDistrib.of_ae_eq
    (measurable_blend (more s r) t p y).aemeasurable ?_).trans (he.trans hh)
  have hx : MeasurePreserving Prod.fst ((σ.prod Q).prod P : Measure Double) (σ.prod Q) :=
    measurePreserving_fst
  filter_upwards [hx.quasiMeasurePreserving.ae (ae_all_iff.mpr
    (fun i => split hq s r (p i)))] with v hv
  refine Prod.ext rfl (funext fun i => ?_)
  change Profiles.evolve t (full (more s r) (p i) v.1,v.2) (y i) =
    Profiles.evolve t (Profiles.evolve r (full s (p i) v.1,remaining s r v.1.2),v.2) (y i)
  rw [show Profiles.evolve r (full s (p i) v.1,remaining s r v.1.2) =
    full (more s r) (p i) v.1 from hv i _ ⟨0,fun x => (add_zero _).symm⟩]

private theorem suffix_pair (hp : Normalized σ P) (r t : Time) (μ : Measure Pair)
    [IsProbabilityMeasure μ] :
    IdentDistrib
      (Prod.map id fun F => (slice 0 r.val r.property F,remaining r t F))
      (Prod.map id (Prod.map (slice 0 r.val r.property) (slice 0 t.val t.property)))
      (μ.prod (P : Measure Passage)) (μ.prod ((P : Measure Passage).prod P)) := by
  have h₁ := TiltLaw.measurable_slice r.property
  have h₂ := TiltLaw.measurable_slice t.property
  have h₃ : Measurable (remaining r t) := TiltLaw.measurable_slice _
  refine ⟨(measurable_id.prodMap (h₁.prodMk h₃)).aemeasurable,
    (measurable_id.prodMap (h₁.prodMap h₂)).aemeasurable,?_⟩
  have hi : IndepFun (slice 0 r.val r.property) (remaining r t) (P : Measure Passage) :=
    TiltLaw.slice_two r.property (TiltLaw.later _ _) hp.field.slabs
  have hm := hp.field.translations 0 r.val
  rw [← Measure.map_prod_map _ _ measurable_id (h₁.prodMk h₃),
    ← Measure.map_prod_map _ _ measurable_id (h₁.prodMap h₂),
    hi.map_prod_eq_prod_map_map h₁.aemeasurable h₃.aemeasurable,
    TiltLaw.remaining_eq,← Measure.map_map h₂ hm.measurable,hm.map_eq,Measure.map_prod_map _ _ h₁ h₂]

theorem suffix_law (hq : Normalized σ Q) (hp : Normalized σ P)
    (s r t : Time) (p y : Fin n → ℝ) :
    IdentDistrib (blend s (more r t) p y) (inserted s r t p y)
      ((σ.prod Q).prod P : Measure Double)
      (((σ.prod Q).prod P).prod P : Measure (Double × Passage)) := by
  have hf := Flat.group_last (σ.prod Q : Measure Pair) (P : Measure Passage) (P : Measure Passage)
  have hi := suffix_pair hp r t (σ.prod Q)
  have he := hi.comp ((measurable_inserted s r t p y).comp hf.measurable)
  have hh := Flat.via hf (measurable_inserted s r t p y)
  refine (IdentDistrib.of_ae_eq
    (measurable_blend s (more r t) p y).aemeasurable ?_).trans (he.trans hh)
  have hx (i : Fin n) : MeasurePreserving (fun v : Double => (advance s (p i) v.1,v.2))
      ((σ.prod Q).prod P : Measure Double) (σ.prod P) :=
    (hq.stationary s _).prod (MeasurePreserving.id _)
  filter_upwards [ae_all_iff.mpr (fun i => (hx i).quasiMeasurePreserving.ae
    (split hp r t (p i)))] with v hv
  refine Prod.ext rfl (funext fun i => ?_)
  exact congrArg (fun g : Line => g (y i)) (hv i _ (shifted _ _ _)).symm

end

end KPZ.Exchange
