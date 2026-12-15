module

public import KPZ.Response.CoarseData

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open Band

variable {S : Set ℝ} {y z : Input} {i x c : ℤ} {a b K N : ℝ}
    {p q w : List Move} {J : Problem N} {F : Frame} {e : Ends} {D : Box}

theorem Sound.suffix (h : Sound S y) (ha : a ∈ S) (hb : b ∈ S) {c : ℝ} (hc : c ∈ S)
    (hab : a ≤ b) (hbc : b ≤ c) (hw : Segment (read y a c) x (p++q))
    (hp : Segment (read y a b) x p) : Segment (read y b c) (endpoint x p) q := by
  obtain ⟨f,g,he,hf,hg⟩ := h.split ha hc hb hab hbc hw
  obtain ⟨B,h₁,h₂⟩ := (hp.and hf).exists
  obtain ⟨rfl,rfl⟩ := Exposure.matching_prefix h₁ h₂ he
  exact hg

theorem Problem.total_middle (J : Problem N) (a b : ℝ) (i : ℤ) (p w q : List Move) :
    J.total i (p++w++q) =
      J.front a i p + earned a b w + J.back b (endpoint (endpoint (J.site i) p) w) q := by
  rw [J.total_split b,J.front_add a b,endpoint_append]

theorem Problem.pieces (J : Problem N) (h : Sound S y) (h₀ : 0 ∈ S) (hN : N ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (h₁ : 0 ≤ a) (hab : a ≤ b) (h₂ : b ≤ N)
    (hi : i ∈ J.starts) (hp : Segment (read y 0 a) (J.site i) p)
    (hw : Segment (read y a b) (endpoint (J.site i) p) w)
    (he : endpoint (endpoint (J.site i) p) w = x)
    (hq : Segment (read y b N) x q) (hf : endpoint x q ∈ J.stops) :
    J.Admits y i (p++w++q) := by
  refine ⟨hi,h.concat h₀ hb hN (h₁.trans hab) h₂ (h.concat h₀ ha hb h₁ hab hp hw)
    (by rwa [endpoint_append,he]),?_⟩
  rwa [endpoint_append,endpoint_append,he]

theorem Problem.Valid.pieces (hJ : J.Valid y) (h : Sound S y) (h₀ : 0 ∈ S) (hN : N ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (h₁ : 0 ≤ a) (hab : a ≤ b) (h₂ : b ≤ N)
    (hi : i ∈ J.starts) (hp : Segment (read y 0 a) (J.site i) p)
    (hw : Segment (read y a b) (endpoint (J.site i) p) w)
    (he : endpoint (endpoint (J.site i) p) w = x)
    (hq : Segment (read y b N) x q) (hf : endpoint x q ∈ J.stops) :
    J.front a i p + earned a b w + J.back b x q ≤ J.maximum y := by
  have hm := hJ.bound _ _ (J.pieces h h₀ hN ha hb h₁ hab h₂ hi hp hw he hq hf)
  rwa [J.total_middle a b,he] at hm

theorem Frame.Ready.first_le (h : F.Ready S N) : 0 ≤ F.u := h.lo.trans F.before

theorem Frame.Ready.last_le (h : F.Ready S N) : F.v ≤ N := h.after.trans h.hi

theorem Witness.front_bound (h : Witness F S y K J e) (hf : F.Ready S N)
    (hy : Sound S y) (hJ : J.Valid y) (ha : a ∈ S) (hu : F.u ≤ a) (hv : a ≤ F.v)
    (hi : i ∈ J.starts) (hp : Segment (read y 0 a) (J.site i) p)
    (he : endpoint (J.site i) p ∈ F.B) :
    J.front a i p + J.back F.top e.z e.q ≤ J.maximum y + K := by
  obtain ⟨w,hw,hh,_,hg⟩ := (h.links a ha hu hv _ he).2
  have hm := hJ.pieces hy hf.initial hf.terminal ha hf.finish (hf.first_le.trans hu)
    (hv.trans hf.after) hf.hi hi hp hw hh h.back h.finish
  linarith

theorem Witness.back_bound (h : Witness F S y K J e) (hf : F.Ready S N)
    (hy : Sound S y) (hJ : J.Valid y) (ha : a ∈ S) (hu : F.u ≤ a) (hv : a ≤ F.v)
    (hx : x ∈ F.B) (hq : Segment (read y a N) x q) (he : endpoint x q ∈ J.stops) :
    J.front F.low e.i e.p + J.back a x q ≤ J.maximum y + K := by
  obtain ⟨w,hw,hh,_,hg⟩ := (h.links a ha hu hv _ hx).1
  have hm := hJ.pieces hy hf.initial hf.terminal hf.start ha hf.lo
    (F.before.trans hu) (hv.trans hf.last_le) h.start h.front hw hh hq he
  linarith

theorem Witness.outside_bound (h : Witness F S y K J e) (hf : F.Ready S N)
    (hy : Sound S y) (hJ : J.Valid y) (ha : a ∈ S) (hb : b ∈ S)
    (hu : F.u ≤ a) (hab : a ≤ b) (hv : b ≤ F.v)
    (hi : i ∈ J.starts) (hp : Segment (read y 0 a) (J.site i) p)
    (he : endpoint (J.site i) p ∈ F.B)
    (hx : x ∈ F.B) (hq : Segment (read y b N) x q) (ht : endpoint x q ∈ J.stops) :
    J.front a i p + J.back b x q ≤ J.maximum y + 4*K := by
  have h₁ := h.front_bound hf hy hJ ha hu (hab.trans hv) hi hp he
  have h₂ := h.back_bound hf hy hJ hb (hu.trans hab) hv hx hq ht
  have h₃ := h.budget
  unfold Ends.base at h₃
  linarith

theorem Witness.cap (h : Witness F S y K J e) (hf : F.Ready S N)
    (hy : Sound S y) (hJ : J.Valid y) :
    Bound S y F.u F.v F.B (4*K) := by
  intro a ha b hb hu hab hv x hx w hw he
  obtain ⟨r,hr,hh,_,hg⟩ := (h.links a ha hu (hab.trans hv) x hx).1
  change endpoint (endpoint (J.site e.i) e.p) r = x at hh
  have hp := hy.concat hf.initial hf.start ha hf.lo (F.before.trans hu) h.front hr
  have hq := hy.concat hf.initial ha hb (hf.first_le.trans hu) hab hp
    (show Segment _ _ w by rw [endpoint_append,hh]; exact hw)
  have h₁ := h.front_bound hf hy hJ hb (hu.trans hab) hv h.start hq
    (by rwa [endpoint_append,endpoint_append,hh])
  have h₂ := h.budget
  unfold Ends.base at h₂
  rw [J.front_add a b,J.front_add F.low a] at h₁
  linarith

theorem Witness.control {L : ℝ} (h : Witness F S y K J e) (hf : F.Ready S N)
    (hJ : J.Valid y) (he : Edit S F.u F.v (Band.inner F.t F.c) y z)
    (hl : 0 < L) (hl' : 4*K ≤ L)
    (hm : Margin S F.B F.u F.v (spatialWidth F.t) L z) :
    Control S y z F.t F.c F.u F.v L :=
  ⟨he,hf.large,hl,fun _ ha _ hb hu hab hv _ hx _ hp hr =>
    (h.cap hf he.old hJ _ ha _ hb hu hab hv _ hx _ hp hr).trans hl',hm⟩

end Coarse

end Coordinates

end Response

end
end KPZ
