module

public import KPZ.NestReplace.Time

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse Band

variable {S : Set ℝ} {y z : Input} {i j x : ℤ} {u v a b K L N : ℝ}
  {p q w f : List Move} {J : Problem N} {F : Frame} {e : Ends} {D : Box}

variable (h : Replacement F S u v K D y z J e)

include h

theorem Replacement.front_bound (ha : a ∈ S) (hu : u ≤ a) (hv : a ≤ v)
    (hi : i ∈ J.starts) (hp : Segment (read y 0 a) (J.site i) p)
    (he : adj D (endpoint (J.site i) p)) :
    J.front a i p + J.back F.top e.z e.q ≤ J.maximum y + K := by
  obtain ⟨w,hw,hh,hg⟩ := (h.join (.inl rfl) a ha hu hv _ he).2
  have hm := h.valid.pieces h.old h.ready.initial h.ready.terminal ha h.ready.finish
    (h.start.trans hu) (hv.trans h.high) h.ready.hi hi hp hw hh h.back h.finish
  linarith

theorem Replacement.back_bound (ha : a ∈ S) (hu : u ≤ a) (hv : a ≤ v)
    (hx : adj D x) (hq : Segment (read y a N) x q) (he : endpoint x q ∈ J.stops) :
    J.front F.low e.i e.p + J.back a x q ≤ J.maximum y + K := by
  obtain ⟨w,hw,hh,hg⟩ := (h.join (.inl rfl) a ha hu hv _ hx).1
  have hm := h.valid.pieces h.old h.ready.initial h.ready.terminal h.ready.start ha
    h.ready.lo (h.low.trans hu) (hv.trans h.stop) h.index h.front hw hh hq he
  linarith

theorem Replacement.outside (ha : a ∈ S) (hb : b ∈ S)
    (hu : u ≤ a) (hab : a ≤ b) (hv : b ≤ v)
    (hi : i ∈ J.starts) (hp : Segment (read y 0 a) (J.site i) p)
    (he : adj D (endpoint (J.site i) p))
    (hx : adj D x) (hq : Segment (read y b N) x q) (ht : endpoint x q ∈ J.stops) :
    J.front a i p + J.back b x q ≤ e.base J F + 4*K := by
  have h₁ := h.front_bound ha hu (hab.trans hv) hi hp he
  have h₂ := h.back_bound hb (hu.trans hab) hv hx hq ht
  have h₃ := (abs_le.mp h.budget).2
  unfold Ends.base at *
  linarith

theorem Replacement.delta : J.maximum y ≤ e.base J F + K :=
  by linarith [(abs_le.mp h.budget).2]


end Nest

end Coordinates

end Response

end
end KPZ
