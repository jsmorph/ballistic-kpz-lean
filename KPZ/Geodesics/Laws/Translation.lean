module

public import KPZ.Geodesics.Laws.Vertices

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

def shift (x s : ℝ) : C(R4up,R4up) :=
  ⟨fun z => ⟨(z.1.1+x,z.1.2.1+s,z.1.2.2.1+x,z.1.2.2.2+s),add_lt_add_left z.2 s⟩,
    by fun_prop⟩

def translate (i j : ℤ) (v : Vertex) : Vertex :=
  (v.1+i,v.2.1+j,v.2.2.1+i,v.2.2.2+j)

def translateClocks (i j : ℤ) : Timeline → Timeline :=
  spaceMap (Equiv.addRight i) ∘ timeShift j

theorem translate_law (i j : ℤ) : MeasurePreserving (translateClocks i j) process process :=
  (spaceMap_law _).comp (timeShift_law _)

theorem grid_translate (hn : 0 < n) (hw : 0 < w) (hv : v.2.1 < v.2.2.2)
    (i j : ℤ) (α : ℝ) (ρ : Timeline) :
    Intrinsic.field n w α ρ (gridPoint n w (translate i j v)) =
      Intrinsic.field n w α (translateClocks i j ρ) (gridPoint n w v) := by
  have hu : (translate i j v).2.1 < (translate i j v).2.2.2 := add_lt_add_left hv _
  rw [gridPoint_grid hn hw hu,gridPoint_grid hn hw hv]
  simp [translate,translateClocks,spaceMap,timeShift,score0,score_shift,duration]

theorem translation (hw : Tendsto W atTop atTop) (A : ℕ → ℝ) (x s : ℝ) :
    Symmetric W A (shift x s) := by
  let i (n : ℕ) := coord x (W n)
  let j (n : ℕ) := coord s n
  refine ⟨fun _ => 0,fun _ => 0,fun n => translateClocks (i n) (j n),
    tendsto_const_nhds,tendsto_const_nhds,fun n => translate_law _ _,?_⟩
  intro q
  refine ⟨fun n => gridPoint n (W n) (translate (i n) (j n) (vertex n (W n) q)),_,
    ?_,vertex_tends hw q,?_⟩
  · exact grid_tends (q := shift x s q) (shift_tends hw _ _)
      (shift_tends tendsto_natCast_atTop_atTop _ _) (shift_tends hw _ _)
      (shift_tends tendsto_natCast_atTop_atTop _ _)
  filter_upwards [eventually_gt_atTop 0,hw.eventually_gt_atTop 0,vertex_order W q] with n hn hw hv
  exact Eventually.of_forall fun ρ => by
    rw [observe_zero,observe_zero,grid_translate hn hw hv]

theorem shifts (hw : Tendsto W atTop atTop) (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) (x s : ℝ) :
    MeasurePreserving (shiftField x s) (ν : Measure Passage) ν :=
  (translation hw A x s).transfer hk hf

end Laws

end
end KPZ.Geodesics
