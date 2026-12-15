module

public import KPZ.PointSource.Units
public import KPZ.Transition.Conditional

@[expose] public section

namespace KPZ.FlatProfile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Profiles Calibration Fields Interpolation Intrinsic Intervals Geodesics KPZDirectedLandscape
noncomputable section

variable {n m : ℕ} {w α R δ : ℝ} {η : Timeline} {P : FieldLaw}
  {W A : ℕ → ℝ} {k : ℕ → ℕ}

def profile (n : ℕ) (w α : ℝ) (ω : Slice) : Line :=
  PointSource.gridLine n w α fun i => height i ω

theorem profile_grid (hw : 0 < w) (n : ℕ) (α : ℝ) (ω : Slice) (i : ℤ) :
    profile n w α ω (i/w) = ((height i ω:ℝ) - speed*n)/α := by
  simp only [profile,PointSource.gridLine,ContinuousMap.coe_mk,mul_div_cancel₀ _ hw.ne',line_int]

@[fun_prop] theorem measurable_profile (n : ℕ) (w α : ℝ) : Measurable (profile n w α) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun y => ?_
  exact measurable_line (w*y) (f := fun i ω => ((height i ω:ℝ)-speed*n)/α) (fun _ => by fun_prop)

def profileLaw (n : ℕ) (w α : ℝ) : LineLaw :=
  ⟨(clocks n).map (profile n w α),
    (Measure.isProbabilityMeasure_map_iff (measurable_profile _ _ _).aemeasurable).mpr inferInstance⟩

def clocksAt (n : ℕ) (η : Timeline) : Slice := reverse (Spatial.history n η)

theorem clocksAt_law (n : ℕ) : MeasurePreserving (clocksAt n) process (clocks n) :=
  (reverse_clocks _).comp (past_clock n)

theorem reversed (n : ℕ) (η : Timeline) : reverse (clocksAt n η) = Spatial.history n η := by
  funext B
  exact List.reverse_reverse _

def observed (n : ℕ) (w α : ℝ) (η : Timeline) : Passage × Line :=
  (Spatial.layer n w α η,profile n w α (clocksAt n η))

@[fun_prop] theorem measurable_observed (n : ℕ) (w α : ℝ) : Measurable (observed n w α) :=
  (Spatial.layer_law _ _ _).measurable.prodMk
    ((measurable_profile _ _ _).comp (clocksAt_law _).measurable)

def joint (n : ℕ) (w α : ℝ) (η : Timeline) : Passage × Line × Line :=
  (Spatial.layer n w α η,profile n w α (clocksAt n η),
    PointSource.parabolic (PointSource.profile n w α (clocksAt n η)))

def extend (p : Passage × Line) : Passage × Line × Line :=
  (p.1,p.2,PointSource.parabolic (Flat.row unitTime p.1))

@[fun_prop] theorem continuous_extend : Continuous extend :=
  continuous_fst.prodMk (continuous_snd.prodMk
    (PointSource.continuous_parabolic.comp ((Flat.continuous_row _).comp continuous_fst)))

theorem joint_ae (hn : 0 < n) (w α : ℝ) :
    joint n w α =ᵐ[process] extend ∘ observed n w α := by
  filter_upwards [(clocksAt_law n).quasiMeasurePreserving.ae (PointSource.profile_ae n w α)]
    with η h
  have he : Flat.row unitTime = Flat.fromPoint unitTime 0 0 := by
    ext F y
    simp [Flat.row_apply,Flat.fromPoint_apply]
  simp only [joint, Function.comp_apply, observed, extend, he,
    PointSource.layer_profile hn, h, reversed]

def limit (F : Passage) : Passage × Line × Line :=
  (F,Transition.output unitTime 0 F,PointSource.parabolic (Flat.row unitTime F))

end

end KPZ.FlatProfile
