module

public import KPZ.Geodesics.Laws.Prospective

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Laws

open Intrinsic Intervals Interpolation Fields Calibration
open KPZDirectedLandscape.FieldProbability

variable {W A : ℕ → ℝ} {k : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T : ℝ≥0}
  {i j o : ℤ} {n m : ℕ} {ρ : Timeline} {w α : ℝ}
  {q : R4up} {v : Vertex} {l : ℤ}

def invert : C(R4up,R4up) :=
  ⟨fun z => ⟨(z.1.2.2.1,-z.1.2.2.2,z.1.1,-z.1.2.1),neg_lt_neg z.property⟩,by fun_prop⟩

def reverseField (F : Passage) := F.comp invert

def rewind (v : Vertex) : Vertex := (v.2.2.1,-v.2.2.2,v.1,-v.2.1)

theorem grid_reversal (hn : 0 < n) (hw : 0 < w) (ha : 0 < α)
    (hv : v.2.1 < v.2.2.2) :
    ∀ᵐ ρ ∂process,
      observe w⁻¹ α⁻¹ (gridPoint n w (rewind v)) (Intrinsic.field n w α ρ) =
      observe w⁻¹ α⁻¹ (gridPoint n w v) (Intrinsic.field n w α (backwards ρ)) := by
  have hu : (rewind v).2.1 < (rewind v).2.2.2 := neg_lt_neg hv
  filter_upwards [(clock_law (-(v.2.2.2:ℝ)) (-(v.2.1:ℝ))).quasiMeasurePreserving.ae
    (score_reversal _)] with ρ h
  rw [observe_grid hn hw ha hu,observe_grid hn hw ha hv]
  simp only [rewind,Int.cast_neg,backwards,h v.2.2.1 v.1,duration,neg_sub_neg]

theorem reversal (hw : Tendsto W atTop atTop) (ha : Tendsto A atTop atTop) :
    Symmetric W A invert := by
  refine ⟨W⁻¹,A⁻¹,fun _ => backwards,hw.inv_tendsto_atTop,ha.inv_tendsto_atTop,
    fun _ => backwards_law,?_⟩
  intro q
  refine ⟨fun n => gridPoint n (W n) (rewind (vertex n (W n) q)),_,
    ?_,vertex_tends hw q,?_⟩
  · exact grid_tends (q := invert q) (round_tendsto hw _)
      (reflect_tends tendsto_natCast_atTop_atTop _) (round_tendsto hw _)
      (reflect_tends tendsto_natCast_atTop_atTop _)
  filter_upwards [eventually_gt_atTop 0,hw.eventually_gt_atTop 0,ha.eventually_gt_atTop 0,
    vertex_order W q] with n hn hw ha hv
  exact grid_reversal hn hw ha hv

theorem reverses (hw : Tendsto W atTop atTop) (ha : Tendsto A atTop atTop)
    (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    MeasurePreserving reverseField (ν : Measure Passage) ν :=
  (reversal hw ha).transfer hk hf

end Laws

end
end KPZ.Geodesics
