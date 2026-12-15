module

public import KPZ.Interpolation.Increment
public import KPZ.Intervals.Process
public import KPZ.Fields.Point
public import KPZDirectedLandscape

@[expose] public section

namespace KPZ.Intrinsic

open MeasureTheory Filter Set Topology Interpolation Intervals Fields Calibration
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal
noncomputable section

abbrev Passage := KPZDirectedLandscape.Field

theorem domain_open : IsOpen {z : Quad | z.2.1 < z.2.2.2} :=
  isOpen_lt (by fun_prop) (by fun_prop)

scoped instance : LocallyCompactSpace R4up := domain_open.locallyCompactSpace
scoped instance : PolishSpace Passage := polishSpace_continuousMap_real R4up

theorem coordinates : Isometry (fun z : R4up => fourCoordinates z.1) :=
  isometry_fourCoordinates.comp (Isometry.of_dist_eq fun _ _ => rfl)

variable {n : ℕ} {W A : ℝ}

def raw (i : Vertex) (ω : Timeline) : ℝ :=
  if i.2.1 < i.2.2.2 then
    Q0 (duration i.2.1 i.2.2.2) i.1 i.2.2.1 (ω (i.2.1,i.2.2.2))
  else 0

@[fun_prop] theorem measurable_raw (i : Vertex) : Measurable (raw i) := by
  unfold raw
  split_ifs
  · exact (measurable_Q0 _ _ _).comp (measurable_pi_apply _)
  exact measurable_const

def value (A : ℝ) (i : Vertex) : Timeline → ℝ := (-A⁻¹) • raw i

@[fun_prop] theorem measurable_value (A : ℝ) (i : Vertex) : Measurable (value A i) :=
  (measurable_raw _).const_smul _

/-- The interpolated passage field on the time mesh 1/n, spatial mesh 1/W,
and cost scale A.  A nonpositive duration receives value zero. -/
def field (n : ℕ) (W A : ℝ) (ω : Timeline) : Passage where
  toFun z := rectangle (scale W n z.1) (value A) ω
  continuous_toFun := (continuous_rectangle W n (fun i => value A i ω)).comp
    continuous_subtype_val

@[fun_prop] theorem measurable_field (n : ℕ) (W A : ℝ) : Measurable (field n W A) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_rectangle _ (measurable_value A)

def law (n : ℕ) (W A : ℝ) : FieldLaw :=
  ⟨process.map (field n W A),
    (Measure.isProbabilityMeasure_map_iff (measurable_field n W A).aemeasurable).mpr inferInstance⟩

theorem law_eq (n : ℕ) (W A : ℝ) :
    (law n W A : Measure Passage) = process.map (field n W A) := rfl

theorem field_grid (hn : 0 < n) (hw : 0 < W) (A : ℝ)
    {i : Vertex} (hi : i.2.1 < i.2.2.2) (ω : Timeline) :
    field n W A ω ⟨embed W n i,div_lt_div_of_pos_right
      (Int.cast_lt.mpr hi) (Nat.cast_pos.mpr hn)⟩ = value A i ω := by
  change rectangle (scale W n (embed W n i)) (value A) ω = _
  rw [rectangle_embed hw (Nat.cast_pos.mpr hn)]

end
end KPZ.Intrinsic
