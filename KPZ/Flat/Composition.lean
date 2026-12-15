module

public import KPZ.Flat.Stationary

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

open TiltLaw (slice more later remaining frame)

variable {σ : LineLaw} {P Q : FieldLaw} {τ s t : Time} {w : Pair}

abbrev Images := Line × Line
abbrev Double := Pair × Passage

def along (τ : Time) (w : Pair) : Images := (w.1,Profiles.evolve τ w)

def twice (s t : Time) (w : Double) : Images :=
  (w.1.1,Profiles.evolve t (Profiles.evolve s w.1,w.2))

@[fun_prop] theorem measurable_along (τ : Time) : Measurable (along τ) :=
  measurable_fst.prodMk (measurable_evolve τ)

@[fun_prop] theorem measurable_twice (s t : Time) : Measurable (twice s t) :=
  (measurable_fst.comp measurable_fst).prodMk ((measurable_evolve t).comp
    (((measurable_evolve s).comp measurable_fst).prodMk measurable_snd))

def firstTwo (s t : Time) (w : Pair) : Double :=
  (frame s w,remaining s t w.2)

def separateTwo (s t : Time) (w : Double) : Double :=
  (frame s w.1,slice 0 t.val t.property w.2)

@[fun_prop] theorem measurable_firstTwo (s t : Time) : Measurable (firstTwo s t) :=
  (TiltLaw.measurable_frame _).prodMk ((TiltLaw.measurable_slice _).comp measurable_snd)

@[fun_prop] theorem measurable_separateTwo (s t : Time) : Measurable (separateTwo s t) :=
  ((TiltLaw.measurable_frame _).comp measurable_fst).prodMk
    ((TiltLaw.measurable_slice _).comp measurable_snd)

theorem firstTwo_law (h : Laws.Limit P) (σ : LineLaw) (s t : Time) :
    IdentDistrib (firstTwo s t) (separateTwo s t)
      (σ.prod P : Measure Pair) ((σ.prod P).prod P : Measure Double) := by
  have hm : Measurable (fun w : Pair => remaining s t w.2) :=
    (TiltLaw.measurable_slice _).comp measurable_snd
  have hi : IndepFun (frame s) (fun w : Pair => remaining s t w.2) (σ.prod P : Measure Pair) := by
    have hh := independent_products
      (indepFun_const_right (μ := (σ : Measure Line)) (id : Line → Line) ())
      (TiltLaw.slice_two s.property (later s t) h.slabs) measurable_id measurable_const
      (TiltLaw.measurable_slice _) (TiltLaw.measurable_slice _)
    exact hh.comp measurable_id measurable_snd
  have hs : MeasurePreserving Prod.snd (σ.prod P : Measure Pair) P := measurePreserving_snd
  have he : (σ.prod P : Measure Pair).map (fun w => remaining s t w.2) =
      (P : Measure Passage).map (slice 0 t.val t.property) := by
    rw [TiltLaw.remaining_eq]
    have hh := (h.translations 0 s.val).comp hs
    exact ((Measure.map_map (TiltLaw.measurable_slice _) hh.measurable).symm.trans
      (congrArg (Measure.map _) hh.map_eq))
  refine ⟨(measurable_firstTwo _ _).aemeasurable,(measurable_separateTwo _ _).aemeasurable,?_⟩
  unfold firstTwo
  rw [hi.map_prod_eq_prod_map_map (TiltLaw.measurable_frame _).aemeasurable hm.aemeasurable,he,
    Measure.map_prod_map _ _ (TiltLaw.measurable_frame _) (TiltLaw.measurable_slice _)]
  rfl

theorem compose_eq (hg : Geometry w.2) (h₁ : localized s w)
    (h₂ : localized t (Profiles.evolve s w,remaining s t w.2))
    (h₃ : localized (more s t) w) :
    twice s t (firstTwo s t w) = along (more s t) w := by
  refine Prod.ext rfl ?_
  ext y
  change Profiles.evolve t (Profiles.evolve s w,remaining s t w.2) y =
    Profiles.evolve (more s t) w y
  have hm (x : ℝ) := hg.composition 0 s.val (more s t).val s.property (later s t) x y
  apply le_antisymm
  · obtain ⟨z,hz⟩ := (h₂.maximizes y).1
    obtain ⟨x,hx⟩ := (h₁.maximizes z).1
    have ha := (hm x).2 (mem_range_self z)
    have hb := (h₃.maximizes y).2 (mem_range_self x)
    simp only [offer] at hz hx hb
    change Profiles.evolve s w z + fieldAt w.2 s.val (more s t).val (later s t) z y = _ at hz
    linarith only [hx,hz,ha,hb]
  obtain ⟨x,hx⟩ := (h₃.maximizes y).1
  obtain ⟨z,hz⟩ := (hm x).1
  have ha := (h₁.maximizes z).2 (mem_range_self x)
  have hb := (h₂.maximizes y).2 (mem_range_self z)
  simp only [offer] at hx ha hb
  change Profiles.evolve s w z + fieldAt w.2 s.val (more s t).val (later s t) z y ≤ _ at hb
  linarith only [hx,hz,ha,hb]

theorem semigroup (h : Normalized σ P) (hs : Growth σ) (s t : Time) :
    IdentDistrib (along (more s t)) (twice s t)
      (σ.prod P : Measure Pair) ((σ.prod P).prod P : Measure Double) := by
  have hi := (firstTwo_law h.field σ s t).comp (measurable_twice s t)
  have he : twice s t ∘ firstTwo s t =ᵐ[(σ.prod P : Measure Pair)] along (more s t) := by
    have hm := (h.field.translations 0 s.val).quasiMeasurePreserving.ae (good_ae h)
    have hx := evolved_growth h hs s
    rw [ProbabilityMeasure.toMeasure_prod] at hx ⊢
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae (good_ae h),
      Measure.quasiMeasurePreserving_snd.ae h.field.geometry,
      Measure.quasiMeasurePreserving_snd.ae hm,hx] with w hf hF hg hK hu
    apply compose_eq hg (hF s _ hf) _ (hF _ _ hf)
    rw [TiltLaw.remaining_eq]
    exact hK t _ hu
  exact (IdentDistrib.of_ae_eq hi.aemeasurable_fst he).symm.trans hi

end
end KPZ.Flat
