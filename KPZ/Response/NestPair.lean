module

public import KPZ.Response.NestWitness
public import KPZ.Response.NestEvidence

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Geometry Calibration

variable {μ : Modulus} {d : Bounds μ} {c : Center} {z : Tile} {N r : ℝ≥0} {T : Set ℝ}
    {x y : Input} {a b : ℝ} {Q K τ : ℝ} {i j : ℤ} {w : List Move}
variable {J : Prizes} {L : ℝ} {f : Experiment} {n : ℝ≥0} {ρ : ℝ}

theorem Nearby.anchor (h : Nearby d.Q c z N r T)
    (hw : Geometry.Witness J N c (recenter c x) L i) (hi : |(i:ℝ)| ≤ 1) :
    Visits (relative c T) (recenter c x) c (8*r)
      (source J c hw.index) (hw.front++hw.back) := by
  refine ⟨0,offset_zero _ _,by rw [abs_zero]; positivity,i,
    ⟨hw.front,hw.back,rfl,hw.first,hw.finish⟩,?_⟩
  rw [NearZero,one_mul]
  exact hi.trans (h.width.trans (spatialWidth_mono h.pos (up_mono r)))

theorem old_witness {e : Ends} (h : EndsNear d c z N r x (Annulus.objective J N) e)
    (hz : Nearby d.Q c z N r T) (hx : Clear μ d.K τ c N r T x) :
    Coarse.Witness (frame d.Q r z) T x (d.C*beta (6*r)) (Annulus.objective J N) e := by
  refine ⟨h.start,h.front,h.back,h.finish,?_,h.links hz hx⟩
  have hC := mul_nonneg (zero_le_one.trans d.cost) (beta_pos r).le
  linarith only [(abs_le.mp h.budget).2,d.scale hz.pos,hC]

def Paired (d : Bounds μ) (c : Center) (z : Tile) (N r : ℝ≥0) (x : Input)
    (f : Experiment) :=
  ∃ e g, EndsNear d c z N r x (Annulus.objective f.A N) e ∧
    EndsNear d c z N r x (Annulus.objective f.B N) g ∧
    Apart (read x 0 (frame d.Q r z).low) (f.A.site e.i) e.p (f.B.site g.i) g.p

theorem Clear.paired (h : Clear μ d.K τ c N r T x) (hz : Nearby d.Q c z N r T)
    (he : Evidence f n N ρ L (c,recenter c x)) (hL : L ≤ beta r) :
    Paired d c z N r x f := by
  obtain ⟨A,B,hAB⟩ := he.witnesses
  obtain ⟨e,he₁,hi,hv⟩ := h.ends hz (he.max (.inl rfl)) hL A.near (hz.anchor A (by norm_num))
  obtain ⟨g,hg,hj,hw⟩ := h.ends hz (he.max (.inr rfl)) hL B.near (hz.anchor B (by norm_num))
  refine ⟨e,g,he₁,hg,?_⟩
  have h₁ : Segment (read x 0 c.2) (f.A.site A.index) A.front := by
    rw [h.segment hz.ready.initial hz.center,zero_sub,sub_self]
    exact A.first
  have h₂ : Segment (read x 0 c.2) (f.B.site B.index) B.front := by
    rw [h.segment hz.ready.initial hz.center,zero_sub,sub_self]
    exact B.first
  have h₃ : Apart (read x 0 c.2) (f.A.site A.index) A.front (f.B.site B.index) B.front := by
    rw [h.apart hz.ready.initial hz.center,zero_sub,sub_self]
    exact hAB
  exact Annulus.apart_before h.absolute.toSound hz.ready.initial hz.ready.start hz.center
    hz.ready.lo hz.low (old_witness he₁ hz h) (old_witness hg hz h)
    h₁ h₂ hi hj hv hw h₃

theorem EndsNear.replacement {e : Ends}
    (h : EndsNear d c z N r x (Annulus.objective J N) e)
    (hz : Nearby d.Q c z N r T) (hx : Clear μ d.K τ c N r T x)
    (hy : Clear μ d.K τ c N r T y) (he : Set.EqOn x y (box d.Q r z)ᶜ) :
    Replacement (frame d.Q r z) T (left r z) (right r z) (d.H*beta r) (frame d.Q r z).D
      x y (Annulus.objective J N) e where
  ready := hz.ready
  low := by rw [frame_low]; unfold left; linarith only [r.coe_nonneg]
  left := hz.int_left.choose_spec.symm ▸ hz.whole _
  order := by unfold left right; linarith only [r.coe_nonneg]
  right := hz.int_right.choose_spec.symm ▸ hz.whole _
  high := by rw [frame_top]; unfold right; linarith only [r.coe_nonneg]
  old := hx.absolute.toSound
  new := hy.absolute.toSound
  eq := he
  int_left := hz.int_left
  int_right := hz.int_right
  k := mul_nonneg (zero_le_one.trans d.cost) (beta_pos r).le
  valid := hx.absolute.valid hz.ready.initial hz.ready.terminal N.coe_nonneg J
  valid' := hy.absolute.valid hz.ready.initial hz.ready.terminal N.coe_nonneg J
  index := h.start
  front := h.front
  back := h.back
  finish := h.finish
  budget := h.budget
  join := by
    rintro w (rfl|rfl) a ha hu hv i hi
    · exact h.connect hz hx ha hu hv hi
    exact h.connect hz hy ha hu hv hi
  cap := fun _ ha _ hb hu hab hv _ _ hi hw => hy.ceiling hz ha hb hu hab hv hi hw

end Nest

end Coordinates

end Response

end
end KPZ
