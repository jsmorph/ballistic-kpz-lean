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

theorem leg_neg {r : History} (h : Leg r i o m) :
    Leg (r.map (Equiv.neg ℤ)) (-i) (-o) m := by
  obtain ⟨w,hw,rfl,hk⟩ := h
  exact ⟨_,hw.flip,endpoint_flip _ _,by rw [score_flip]; exact hk⟩

theorem arrived_neg (i o : ℤ) (m : ℕ) (ω : Slice) :
    (fromSite i (o-i) m).arrived (relabel (Equiv.neg ℤ) ω) ↔
      (fromSite (-i) ((-o)-(-i)) m).arrived ω := by
  simp only [Target.arrived,← leg_iff,relabel]
  constructor
  · rintro ⟨B,h⟩
    refine ⟨boxes (Equiv.neg ℤ) B,?_⟩
    simpa using leg_neg h
  rintro ⟨B,h⟩
  refine ⟨(boxes (Equiv.neg ℤ)).symm B,?_⟩
  rw [Equiv.apply_symm_apply]
  simpa using leg_neg h

theorem score_neg (i o : ℤ) (ω : Slice) :
    passageScore i o (relabel (Equiv.neg ℤ) ω) = passageScore (-i) (-o) ω := by
  have he (m : ℕ) :
      passageScore i o (relabel (Equiv.neg ℤ) ω) = ↑m ↔
      passageScore (-i) (-o) ω = ↑m := by
    simp only [passageScore_eq,ExactScore,arrived_neg]
  cases h : passageScore i o (relabel (Equiv.neg ℤ) ω) using WithBot.recBotCoe with
  | coe m => exact ((he m).mp h).symm
  | bot =>
    by_contra hh
    obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp (Ne.symm hh)
    exact WithBot.coe_ne_bot (((he m).mpr hm.symm).symm.trans h)

def reflect : C(R4up,R4up) :=
  ⟨fun z => ⟨(-z.1.1,z.1.2.1,-z.1.2.2.1,z.1.2.2.2),z.property⟩,by fun_prop⟩

def reflectField (F : Passage) := F.comp reflect

def flip (v : Vertex) : Vertex := (-v.1,v.2.1,-v.2.2.1,v.2.2.2)

theorem grid_flip (hn : 0 < n) (hw : 0 < w) (hv : v.2.1 < v.2.2.2) (α : ℝ) (ρ : Timeline) :
    Intrinsic.field n w α ρ (gridPoint n w (flip v)) =
      Intrinsic.field n w α (spaceMap (Equiv.neg ℤ) ρ) (gridPoint n w v) := by
  rw [gridPoint_grid hn hw (v := flip v) hv,gridPoint_grid hn hw hv]
  simp only [flip,spaceMap,score0,score_neg]

theorem reflection (hw : Tendsto W atTop atTop) (A : ℕ → ℝ) :
    Symmetric W A reflect := by
  refine ⟨fun _ => 0,fun _ => 0,fun _ => spaceMap (Equiv.neg ℤ),
    tendsto_const_nhds,tendsto_const_nhds,fun _ => spaceMap_law _,?_⟩
  intro q
  refine ⟨fun n => gridPoint n (W n) (flip (vertex n (W n) q)),_,
    ?_,vertex_tends hw q,?_⟩
  · exact grid_tends (q := reflect q) (reflect_tends hw _) (time_tends _)
      (reflect_tends hw _) (time_tends _)
  filter_upwards [eventually_gt_atTop 0,hw.eventually_gt_atTop 0,vertex_order W q] with n hn hw hv
  exact Eventually.of_forall fun ρ => by rw [observe_zero,observe_zero,grid_flip hn hw hv]

theorem reflects (hw : Tendsto W atTop atTop) (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    MeasurePreserving reflectField (ν : Measure Passage) ν :=
  (reflection hw A).transfer hk hf

end Laws

end
end KPZ.Geodesics
