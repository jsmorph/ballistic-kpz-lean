module

public import KPZ.Flat.Products

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

open TiltLaw (more)
open Jump (Triple)

variable {σ : LineLaw} {P Q : FieldLaw} {τ s t : Time}

def bridge (s t : Time) (w : Double) : Images :=
  (back s w.1,Profiles.evolve t (w.1.1,w.2))

def outer (s t : Time) (w : Images × Passage × Passage) : Images :=
  (back s (w.1.1,w.2.1),Profiles.evolve t (w.1.2,w.2.2))

def forward (τ s t : Time) : Triple → Images :=
  outer s t ∘ Prod.map (along τ) id

def backward (τ s t : Time) : Triple → Images :=
  outer s t ∘ Prod.map (against τ) id

@[fun_prop] theorem measurable_bridge (s t : Time) : Measurable (bridge s t) := by
  unfold bridge
  fun_prop

@[fun_prop] theorem measurable_outer (s t : Time) : Measurable (outer s t) := by
  unfold outer
  fun_prop

@[fun_prop] theorem measurable_forward (τ s t : Time) : Measurable (forward τ s t) :=
  (measurable_outer s t).comp ((measurable_along _).prodMap measurable_id)

@[fun_prop] theorem measurable_backward (τ s t : Time) : Measurable (backward τ s t) :=
  (measurable_outer s t).comp ((measurable_against _).prodMap measurable_id)

theorem forward_law (h : Normalized σ P) (hs : Growth σ) (Q : FieldLaw) (τ s t : Time) :
    IdentDistrib (forward τ s t) (bridge s (more τ t))
      ((σ.prod P).prod (Q.prod P) : Measure Triple) ((σ.prod Q).prod P : Measure Double) := by
  let g (w : Images × Passage) : Images := (back s (w.1.1,w.2),w.1.2)
  have hg : Measurable g := by unfold g; fun_prop
  have hi := (with_extra (Q : Measure Passage) (measurable_along _) (measurable_twice _ _)
    (semigroup h hs τ t)).comp hg
  have ha := group_last (σ.prod P : Measure Pair) (Q : Measure Passage) (P : Measure Passage)
  have hb := flip_last (σ : Measure Line) (Q : Measure Passage) (P : Measure Passage)
  exact ((via ha (hg.comp ((measurable_twice τ t).prodMap measurable_id))).trans
    hi.symm).trans (via hb (hg.comp ((measurable_along (more τ t)).prodMap measurable_id))).symm

theorem backward_law (h : Normalized σ Q) (hs : Growth σ) (P : FieldLaw) (τ s t : Time) :
    IdentDistrib (backward τ s t) (bridge (more τ s) t)
      ((σ.prod Q).prod (Q.prod P) : Measure Triple) ((σ.prod Q).prod P : Measure Double) := by
  let g (w : Images × Passage) : Images := (-w.1.2,Profiles.evolve t (-w.1.1,w.2))
  have hg : Measurable g := by unfold g; fun_prop
  have hi := (with_extra (P : Measure Passage) (measurable_along _) (measurable_twice _ _)
    (semigroup h hs τ s)).comp hg
  have h₁ := (sign_law h.brownian Q).prod (MeasurePreserving.id (Q.prod P : Measure (Passage × Passage)))
  have h₂ := (measurePreserving_prodAssoc (σ.prod Q : Measure Pair) (Q : Measure Passage)
    (P : Measure Passage)).symm MeasurableEquiv.prodAssoc
  have hb := (sign_law h.brownian Q).prod (MeasurePreserving.id (P : Measure Passage))
  have hn := ((via (h₂.comp h₁) (hg.comp ((measurable_twice τ s).prodMap measurable_id))).trans
    hi.symm).trans (via hb (hg.comp ((measurable_along (more τ s)).prodMap measurable_id))).symm
  convert hn using 1
  · funext w
    change (-Profiles.evolve s (- -Profiles.evolve τ (sign w.1),w.2.1),
        Profiles.evolve t (w.1.1,w.2.2)) =
      (-Profiles.evolve s (Profiles.evolve τ (sign w.1),w.2.1),
        Profiles.evolve t (- -w.1.1,w.2.2))
    rw [neg_neg,neg_neg]
  · funext w
    simp [g,bridge,back,sign,along]
  · rfl
  · rfl

end
end KPZ.Flat
