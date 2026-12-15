module

public import KPZ.Response.Eligible
public import KPZ.Response.NearMotion
public import KPZ.Fields.WideWindow
public import KPZ.Intervals.Symmetry

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields

namespace Diameter

open Motion Marks
open scoped Exposure

variable {a S t N : ℝ≥0} {D c C u R : ℝ} {x : ℤ} {ξ : Timeline}

/-- An optimal free path whose initial segment of duration S has both
a score lower bound and a bound on every intermediate position. -/
def Tube (a S N : ℝ≥0) (x : ℤ) (D : ℝ) (ξ : Timeline) :=
  ∃ w, FollowsFree a S N x ξ w ∧ speed*S-D*beta S ≤ score w ∧
    ∀ y, visits x w y → |(y:ℝ)-x| ≤ D*spatialWidth S

theorem tube_measurable (a S N : ℝ≥0) (x : ℤ) (D : ℝ) :
    MeasurableSet {ξ | Tube a S N x D ξ} := by
  simp only [Tube,FollowsFree,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun w => MeasurableSet.inter
    (((Segment.measurable _ _).preimage (measurable_pi_apply _)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))) ((MeasurableSet.const _).inter
        (MeasurableSet.const _))

theorem Tube.mono (h : Tube a S N x D ξ) (ht : 0 < S) (he : D ≤ R) : Tube a S N x R ξ := by
  obtain ⟨w,hw,hs,hv⟩ := h
  exact ⟨w,hw,(sub_le_sub_left (mul_le_mul_of_nonneg_right he (beta_pos _).le) _).trans hs,
    fun y hy => (hv y hy).trans (mul_le_mul_of_nonneg_right he (spatialWidth_pos ht).le)⟩

theorem tube_origin (ht : 0 < t) (hc : 0 < c) (hC : C ≤ D) (hD : C+u ≤ c/2*D)
    (hj : ξ (0,N) = join (ξ (0,t),ξ (t,N)))
    (hl : Legal (ξ (0,t),ξ (t,N))) (hn : NearCut t N (beta t) R ξ)
    (hw : Window t (R*maxSpeed*spatialWidth t) (C*beta t) (ξ (0,t)))
    (hp : PathCosts t c u (ξ (0,t))) : Tube 0 t N 0 D ξ := by
  obtain ⟨x,k,hx,hk⟩ := hl.seed_attained 0
  rw [← hj] at hk
  have hb := beta_pos t
  have h₁ := hn _ _ hx (by rw [hk,Nat.cast_add]; exact le_add_of_nonneg_right hb.le)
  have h₂ : |(x:ℝ)| ≤ R*maxSpeed*spatialWidth t := by
    rw [mul_assoc,← radius_mul ht x]
    exact mul_le_mul_of_nonneg_right h₁ (mul_pos maxSpeed_pos (spatialWidth_pos ht)).le
  have h₃ := (hw 0 x (by simpa using (abs_nonneg _).trans h₂) h₂).2
  rw [Q0,score0_eq hx] at h₃
  obtain ⟨w,hseg,he,hs⟩ := Segment.attained hl.first (hl.left 0) hx
  have hs' : speed*t-C*beta t ≤ score w := by rw [hs]; linarith only [(abs_le.mp h₃).2]
  refine ⟨w,?_,(sub_le_sub_left (mul_le_mul_of_nonneg_right hC hb.le) _).trans hs',?_⟩
  · simpa only [FollowsFree,zero_add,NNReal.coe_zero,hs,he] using And.intro hseg hk.le
  intro y hy
  obtain ⟨B,hB⟩ := hseg.exists
  have h₄ := hp.2 B w y hB hy
  rw [Int.cast_zero,sub_zero]
  apply le_of_mul_le_mul_left _ (costSlope_pos ht (half_pos hc))
  have heq : costSlope t (c/2)*(D*spatialWidth t) = c/2*D*beta t := by
    have := spatialWidth_pos ht
    unfold costSlope
    field_simp
  rw [heq]
  linarith only [h₄,hs',mul_le_mul_of_nonneg_right hD hb.le]

theorem segment_shift {w : List Move} {ω : Slice} {z : ℤ}
    (h : Segment (relabel (Equiv.addRight x) ω) z w) :
    Segment ω (z+x) w := by
  let e := Equiv.addRight x
  have ht : Tendsto (boxes e).symm atTop atTop := Force.boxes_tendsto e.symm
  filter_upwards [ht.eventually h] with B hB
  simpa [e,relabel] using hB.shift x

theorem tube_shift (ha : a ≤ N)
    (h : Tube 0 S (N-a) 0 D (spaceMap (Equiv.addRight x) (timeShift a ξ))) :
    Tube a S N x D ξ := by
  obtain ⟨w,⟨hw,he⟩,hs,hv⟩ := h
  have heq : endpoint x w = endpoint 0 w+x := by simpa using endpoint_shift 0 x w
  refine ⟨w,⟨?_,?_⟩,hs,?_⟩
  · simpa [spaceMap,timeShift,add_comm] using segment_shift (x := x) (z := 0)
      (ω := ξ (a,↑(a+S))) (w := w) (by simpa [spaceMap,timeShift,add_comm] using hw)
  · rw [heq]
    simpa [spaceMap,timeShift,seed_shift,NNReal.coe_sub ha,add_comm] using he
  intro y hy
  have h₁ : visits 0 w (y-x) := by
    obtain ⟨r,s,rfl,rfl⟩ := hy
    have h₂ : endpoint x r = endpoint 0 r+x := by simpa using endpoint_shift 0 x r
    exact ⟨r,s,rfl,by rw [h₂,add_sub_cancel_right]⟩
  simpa using hv (y-x) h₁

theorem tube_failure (ha : a ≤ N) (x : ℤ) (S : ℝ≥0) (D : ℝ) :
    process.real {ξ | ¬Tube a S N x D ξ} ≤ process.real {ξ | ¬Tube 0 S (N-a) 0 D ξ} := by
  have h := (spaceMap_law (Equiv.addRight x)).comp (timeShift_law a)
  rw [← h.measureReal_preimage (s := {ξ | ¬Tube 0 S (N-a) 0 D ξ})
    (tube_measurable 0 S (N-a) 0 D).compl.nullMeasurableSet]
  exact measureReal_mono fun _ hn hg => hn (tube_shift ha hg)

end Diameter

end Response

end
end KPZ
