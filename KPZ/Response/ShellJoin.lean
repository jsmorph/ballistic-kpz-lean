module

public import KPZ.Response.ShellBill

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

/-- The integer capacity is the admissible displacement.  Each portion
uses twice its capacity as effective time, so capacities add exactly. -/
structure EstimateOn (y : Input) (ε : ℝ) (R : ℝ≥0) (B a b E : ℝ) : Prop where
  lower : ∀ ⦃i w⦄, Segment (read y a b) i w → Boxed R B i w →
    (1-ε)*bill (1/2) (b-a) ((endpoint i w:ℝ)-i) + earned a b w ≤ E
  upper : ∃ n : ℕ, 2*(n:ℝ) ≤ b-a ∧ b-a ≤ 2*n+E ∧
    ∀ ⦃i j⦄, NearZero R B i → NearZero R B j → |(j:ℝ)-i| ≤ n →
    ∃ w, Segment (read y a b) i w ∧ endpoint i w = j ∧
      4*incline (1/2)-earned a b w ≤ (1+ε)*bill (1/2) (2*n) ((j:ℝ)-i)+E

variable {y : Input} {S : Set ℝ} {ε B a b c E F : ℝ} {R : ℝ≥0}
    {i j : ℤ} {w u v : List Move}

theorem pieces (h : Boxed R B i (u++v)) :
    Boxed R B i u ∧ Boxed R B (endpoint i u) v := by
  constructor
  · rintro z ⟨p,q,rfl,rfl⟩
    exact h ⟨p,q++v,List.append_assoc ..,rfl⟩
  rintro z ⟨p,q,rfl,rfl⟩
  exact h ⟨u++p,q,(List.append_assoc ..).symm,endpoint_append ..⟩

theorem EstimateOn.mono (h : EstimateOn y ε R B a b E) (he : E ≤ F) :
    EstimateOn y ε R B a b F := by
  refine ⟨fun _ _ hw hr => (h.lower hw hr).trans he,?_⟩
  obtain ⟨n,hn,ht,hh⟩ := h.upper
  refine ⟨n,hn,ht.trans (add_le_add le_rfl he),?_⟩
  intro i j hi hj hx
  obtain ⟨w,hw,he',hs⟩ := hh hi hj hx
  exact ⟨w,hw,he',hs.trans (add_le_add le_rfl he)⟩

theorem EstimateOn.append (h : EstimateOn y ε R B a b E)
    (h' : EstimateOn y ε R B b c F) (hy : Sampled S y)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) : EstimateOn y ε R B a c (E+F) := by
  constructor
  · intro i w hw hr
    obtain ⟨u,v,rfl,hu,hv⟩ := hy.split ha hc hb hab.le hbc.le hw
    obtain ⟨h₁,h₂⟩ := pieces hr
    have hp := cone_half.subadd (sub_pos.mpr hab) (sub_pos.mpr hbc)
      ((endpoint i u:ℝ)-i) ((endpoint (endpoint i u) v:ℝ)-endpoint i u)
    rw [show b-a+(c-b) = c-a by ring,add_comm (_-_) (_-_),
      sub_add_sub_cancel] at hp
    rw [earned_append a b c,endpoint_append]
    linarith only [h.lower hu h₁,h'.lower hv h₂,mul_le_mul_of_nonneg_left hp
      (sub_nonneg.mpr hε')]
  obtain ⟨n,hn,hn',hu⟩ := h.upper
  obtain ⟨m,hm,hm',hv⟩ := h'.upper
  refine ⟨n+m,by push_cast; linarith only [hn,hm],by push_cast; linarith only [hn',hm'],?_⟩
  intro i j hi hj hx
  rw [Nat.cast_add] at hx
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := interpolate hi hj hx
  obtain ⟨u,hu,he,hs⟩ := hu hi hz h₁
  obtain ⟨v,hv,hf,ht⟩ := hv hz hj h₂
  refine ⟨u++v,hy.concat ha hb hc hab.le hbc.le hu (by rwa [he]),
    by rwa [endpoint_append,he],?_⟩
  rw [earned_append a b c]
  have hi := cone_half.incline_nonneg
  linarith only [hs,ht,mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1+ε),
    mul_le_mul_of_nonneg_right hε' hi]

theorem EstimateOn.connect (h : EstimateOn y ε R B a b E) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hi : NearZero R B i) (hj : NearZero R B j) (hx : |(j:ℝ)-i| ≤ (b-a)/4)
    (ht : E ≤ (b-a)/2) :
    ∃ w, Segment (read y a b) i w ∧ endpoint i w = j ∧
      -earned a b w ≤ (1+ε)*bill (1/2) (b-a) ((j:ℝ)-i)+(1+2*incline (1/2))*E := by
  obtain ⟨n,hn,hn',hu⟩ := h.upper
  obtain ⟨w,hw,he,hs⟩ := hu hi hj (by linarith only [hx,hn',ht])
  have hq := cone_half.incline_nonneg
  have hp := (price_time (by positivity) hn ((j:ℝ)-i)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (show b-a-2*n ≤ E by linarith only [hn']) hq))
  have hE : 0 ≤ E := by linarith only [hn,hn']
  refine ⟨w,hw,he,?_⟩
  linarith only [hs,hq,mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 1+ε),mul_le_mul_of_nonneg_right hε' (mul_nonneg hq hE)]

end Shell

end Coordinates

end Response

end
end KPZ
