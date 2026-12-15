module

public import KPZ.Response.GeometrySwap
public import KPZ.Response.Tube

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Geometry

open Band

open Fields

variable {S : Set ℝ} {y : Input} {a b v : ℝ} {x z i : ℤ} {w : List Move} {J : Prizes}

theorem field_eq (z : ℤ) (y : Input) (a b : ℝ) :
    field z y (a,b) = relabel (Equiv.addRight (-z)) (read y a b) := by
  have he : (Equiv.addRight z).symm = Equiv.addRight (-z) := by
    ext x
    simp
  unfold field spaceMap
  rw [he]
  rfl

theorem field_segment :
    Segment (field z y (a,b)) x w ↔ Segment (read y a b) (x-z) w := by
  constructor
  · rw [field_eq,sub_eq_add_neg]
    exact Diameter.segment_shift
  intro h
  have ht := Force.boxes_tendsto (Equiv.addRight z).symm
  filter_upwards [ht.eventually h] with B hb
  simpa [field,spaceMap,timeline,relabel] using hb.shift z

theorem field_score (z : ℤ) (y : Input) (a b : ℝ) (i x : ℤ) :
    passageScore i x (field z y (a,b)) = passageScore (i-z) (x-z) (read y a b) := by
  rw [field_eq,score_shift,sub_eq_add_neg,sub_eq_add_neg]

theorem field_flat (z : ℤ) (y : Input) (a b : ℝ) (x : ℤ) :
    flatLevel x (field z y (a,b)) = flatLevel (x-z) (read y a b) := by
  rw [field_eq,flatLevel,flatLevel,seed_shift,sub_eq_add_neg]

theorem arrive_at (h : Annulus.Sampled S y) (ha : a ∈ S) (hb : b ∈ S)
    (hv : J.arrive x (field z y (a,b)) = ↑v) :
    ∃ i ∈ J.indices, ∃ w, Segment (read y a b) (J.site i-z) w ∧
      endpoint (J.site i-z) w = x-z ∧ (score w:ℝ)+J.reward i = v := by
  obtain ⟨i,hi,k,hk,he⟩ := Prizes.arrive_attained hv
  rw [field_score] at hk
  obtain ⟨w,hw,hx,hs⟩ := Segment.attained (h.reg.consistent _ _) (h.depth a ha b hb _) hk
  exact ⟨i,hi,w,hw,hx,by rw [hs,he]⟩

theorem le_arrive (h : Annulus.Sampled S y) (ha : a ∈ S) (hb : b ∈ S)
    (hi : i ∈ J.indices) (hw : Segment (read y a b) (J.site i-z) w)
    (he : endpoint (J.site i-z) w = x-z) :
    ↑((score w:ℝ)+J.reward i) ≤ J.arrive x (field z y (a,b)) := by
  obtain ⟨B,hB⟩ := hw.exists
  obtain ⟨k,hk,hk'⟩ := score_above ((Reversal.score_threshold (h.depth a ha b hb _)).mpr
    ⟨B,w,hB,he,le_rfl⟩)
  rw [← field_score] at hk
  exact le_trans (WithBot.coe_le_coe.mpr (add_le_add (Nat.cast_le.mpr hk') le_rfl))
    (Prizes.le_arrive hi hk)

theorem flat_at (h : Annulus.Sampled S y) (ha : a ∈ S) (hb : b ∈ S) (x z : ℤ) :
    ∃ w, Segment (read y a b) (x-z) w ∧ (score w:ℝ) = flatLevel x (field z y (a,b)) := by
  obtain ⟨j,hj⟩ := freeEnd_exists (h.depth a ha b hb (x-z))
  obtain ⟨w,hw,_,he⟩ := Segment.attained (h.reg.consistent _ _) (h.depth a ha b hb _) hj
  exact ⟨w,hw,by rw [he,field_flat]; rfl⟩

theorem le_flat (h : Annulus.Sampled S y) (ha : a ∈ S) (hb : b ∈ S)
    (hw : Segment (read y a b) (x-z) w) :
    (score w:ℝ) ≤ flatLevel x (field z y (a,b)) := by
  obtain ⟨B,hB⟩ := hw.exists
  rw [field_flat,flatLevel]
  have hd := h.depth a ha b hb (x-z)
  obtain ⟨k,hk,hk'⟩ := score_above ((Reversal.score_threshold hd).mpr
    ⟨B,w,hB,(rfl : endpoint (x-z) w = _),le_rfl⟩)
  exact Nat.cast_le.mpr (hk'.trans ((passageScore_eq.mp hk).le_seed hd))

end Geometry

end Coordinates

end Response

end
end KPZ
