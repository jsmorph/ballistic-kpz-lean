module

public import KPZ.ReferenceCompact.Norm
public import KPZ.Intrinsic.Compact

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}

def coord (n : ℕ) (t : ℝ) : ℤ := ⌊(n:ℝ)^3/2*t⌋

def rounded (n : ℕ) (x : R4up) : Vertex :=
  (site x.val.1 n,coord n x.val.2.1,site x.val.2.2.1 n,coord n x.val.2.2.2)

def atCorner (n : ℕ) (x : R4up) (v : Vertex) :=
  Corners (scale ((n:ℝ)^2) ((n:ℝ)^3/2) x.val) v

theorem rounded_corner (n : ℕ) (x : R4up) : atCorner n x (rounded n x) := by
  unfold atCorner rounded Corners scale
  simp only [site,coord]
  exact ⟨Or.inl (by rw [mul_comm]),Or.inl rfl,Or.inl (by rw [mul_comm]),Or.inl rfl⟩

def sample (n : ℕ) (z : Environment) : Passage where
  toFun x := rectangle (scale ((n:ℝ)^2) ((n:ℝ)^3/2) x.val) (scaled n) z
  continuous_toFun := (continuous_rectangle ((n:ℝ)^2) ((n:ℝ)^3/2)
    (fun i => scaled n i z)).comp continuous_subtype_val

@[fun_prop] theorem measurable_sample (n : ℕ) : Measurable (sample n) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_rectangle _
    (fun _ => (continuous_scaled _ _).measurable)

def law (n : ℕ) : FieldLaw :=
  ⟨field.map (sample n),
    (Measure.isProbabilityMeasure_map_iff (measurable_sample n).aemeasurable).mpr inferInstance⟩

theorem law_eq (n : ℕ) : (law n : Measure Passage) = field.map (sample n) := rfl

theorem sample_law (n : ℕ) : MeasurePreserving (sample n) field (law n) :=
  ⟨measurable_sample _,rfl⟩

theorem sample_grid (hn : 0 < n) {x : R4up} (he : x.val = grid n v₀) (z : Environment) :
    sample n z x = scaled n v₀ z := by
  change rectangle (scale ((n:ℝ)^2) ((n:ℝ)^3/2) x.val) (scaled n) z = _
  rw [he,grid,rectangle_embed (by positivity) (by positivity)]

end
end KPZ.ReferenceCompact
