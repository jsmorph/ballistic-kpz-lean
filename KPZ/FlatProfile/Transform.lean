module

public import KPZ.FlatProfile.RealGrid

@[expose] public section

namespace KPZ.FlatProfile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Profiles Calibration Fields Interpolation Intrinsic Intervals Geodesics KPZDirectedLandscape
noncomputable section

variable {n m : ℕ} {w α R δ : ℝ} {η : Timeline} {P : FieldLaw}
  {W A : ℕ → ℝ} {k : ℕ → ℕ}


variable {w' α' : ℝ} {t : ℝ≥0}

def timeDilation (τ : Time) (F : Passage) : Passage :=
  ⟨fun z => F ⟨(z.1.1,τ.val*z.1.2.1,z.1.2.2.1,τ.val*z.1.2.2.2),
    mul_lt_mul_of_pos_left z.property τ.property⟩,by fun_prop⟩

theorem continuous_timeDilation :
    Continuous (fun p : Time × Passage => timeDilation p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Time × Passage) × R4up => p.1.2
    ⟨(p.2.1.1,p.1.1.val*p.2.1.2.1,p.2.1.2.2.1,p.1.1.val*p.2.1.2.2.2),
      mul_lt_mul_of_pos_left p.2.property p.1.1.property⟩)
  fun_prop

@[simp] theorem timeDilation_unit : timeDilation unitTime = id := by
  ext F z
  simp [timeDilation,unitTime]

private theorem timeDilation_layer {τ : Time} (he : (n : ℝ)*τ.val = t)
    (w α : ℝ) (η : Timeline) :
    timeDilation τ (Spatial.layer n w α η) = realLayer t w α η := by
  ext z
  simp only [timeDilation,ContinuousMap.coe_mk,realLayer,Spatial.layer,Function.comp_apply,
    Laws.reverseField,Laws.invert,ContinuousMap.comp_apply,Intrinsic.field]
  simp [Interpolation.scale,← he,mul_assoc]

def moveLine (a b d : ℝ) (f : Line) : Line :=
  ⟨fun x => a * f (b*x) + d,by fun_prop⟩

private theorem moveLine_grid (hw : 0 < w) (hα : 0 < α) (hα' : 0 < α') (k : ℤ → ℝ) :
    moveLine (α/α') (w'/w) (speed*((n:ℝ)-t)/α') (PointSource.gridLine n w α k) =
      realGrid t w' α' k := by
  ext x
  simp only [moveLine,PointSource.gridLine,realGrid,ContinuousMap.coe_mk,
    ← mul_assoc w, mul_div_cancel₀ _ hw.ne',line,smul_eq_mul]
  field_simp
  ring

abbrev Parameters := Time × ℝ × ℝ × ℝ

def move (q : Parameters) (u : Triple) : Triple :=
  (timeDilation q.1 (fieldDilation q.2.1 q.2.2.1 u.1),
    moveLine q.2.1 q.2.2.1 q.2.2.2 u.2.1,
    PointSource.parabolic (moveLine q.2.1 q.2.2.1 q.2.2.2
      (u.2.2 - PointSource.parabolic 0)))

@[simp] theorem move_identity : move (unitTime,1,1,0) = id := by
  ext u x <;> simp [move,moveLine,PointSource.parabolic]

theorem continuous_move : Continuous (fun p : Parameters × Triple => move p.1 p.2) := by
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (PointSource.continuous_parabolic.comp ?_))
  · exact continuous_timeDilation.comp (continuous_fst.fst.prodMk
      (continuous_fieldDilation.comp
        ((continuous_fst.snd.fst.prodMk continuous_fst.snd.snd.fst).prodMk continuous_snd.fst)))
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_fst.fst.snd.fst.mul (continuous_fst.snd.snd.fst.eval
      (continuous_fst.fst.snd.snd.fst.mul continuous_snd))).add continuous_fst.fst.snd.snd.snd
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.fst.snd.fst.mul
    ((continuous_fst.snd.snd.snd.sub (continuous_const (y := PointSource.parabolic 0))).eval
      (continuous_fst.fst.snd.snd.fst.mul continuous_snd))).add continuous_fst.fst.snd.snd.snd

theorem move_joint {τ : Time} (he : (n:ℝ)*τ.val = t)
    (hw : 0 < w) (hα : 0 < α) (hα' : 0 < α') (η : Timeline) :
    move (τ,α/α',w'/w,speed*((n:ℝ)-t)/α') (joint n w α η) = boundary t w' α' n η := by
  have hp (f : Line) : PointSource.parabolic f - PointSource.parabolic 0 = f := by
    ext x
    simp [PointSource.parabolic]
  simp only [move,joint,boundary,dilation_layer hw hα,timeDilation_layer he,
    profile,PointSource.profile,hp,moveLine_grid hw hα hα']
  rfl

theorem continuous_moveLaw : Continuous
    (fun p : Parameters × ProbabilityMeasure Triple => p.2.map (move p.1)) := by
  have h := (ProbabilityMeasure.continuous_prod (α := Parameters) (β := Triple)).comp
    ((continuous_diracProba.comp continuous_fst).prodMk continuous_snd)
  refine ((ProbabilityMeasure.continuous_map continuous_move).comp h).congr ?_
  intro p
  apply ProbabilityMeasure.toMeasure_injective
  change (((Measure.dirac p.1).prod (p.2 : Measure Triple)).map
    (fun u => move u.1 u.2)) = (p.2 : Measure Triple).map _
  rw [Measure.dirac_prod,Measure.map_map continuous_move.measurable (by fun_prop)]
  rfl

theorem moving {X Y : ℝ≥0 → Timeline → Triple} {p : ℝ≥0 → Parameters}
    (hx : TendstoInDistribution X atTop limit (fun _ => process) (P : Measure Passage))
    (hp : Tendsto p atTop (𝓝 (unitTime,1,1,0)))
    (hy : ∀ t, AEMeasurable (Y t) process)
    (he : ∀ᶠ t in atTop, ∀ η, move (p t) (X t η) = Y t η) :
    TendstoInDistribution Y atTop limit (fun _ => process) (P : Measure Passage) := by
  have hm (t : ℝ≥0) : Measurable (move (p t)) :=
    (continuous_move.comp ((continuous_const (y := p t)).prodMk continuous_id)).measurable
  have ht := (continuous_moveLaw.tendsto _).comp (hp.prodMk_nhds hx.tendsto)
  change Tendsto _ atTop (𝓝 ((P.map limit).map (move (unitTime,1,1,0)))) at ht
  have hid : (P.map limit).map (move (unitTime,1,1,0)) = P.map limit := by
    rw [move_identity]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [hid] at ht
  refine ⟨hy,hx.aemeasurable_limit,ht.congr' ?_⟩
  filter_upwards [he] with t h
  apply ProbabilityMeasure.toMeasure_injective
  change (process.map (X t)).map (move (p t)) = process.map (Y t)
  rw [AEMeasurable.map_map_of_aemeasurable (hm t).aemeasurable (hx.forall_aemeasurable t)]
  exact congrArg (fun f => process.map f) (funext h)

end

end KPZ.FlatProfile
