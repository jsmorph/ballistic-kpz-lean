module

public import KPZ.NestReplace.Cost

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

theorem Replacement.join_back (ha : a ∈ S) (hu : u ≤ a) (hv : a ≤ v)
    (hx : adj D x) (hq : Segment (read y a N) x q) (he : endpoint x q ∈ J.stops) :
    ∃ s, Segment (read z a N) x s ∧ endpoint x s ∈ J.stops ∧
      J.back a x q ≤ J.back a x s + 3*K := by
  obtain ⟨w,hw,hh,hg⟩ := (h.join (.inr rfl) a ha hu hv _ hx).2
  have hb := h.back
  rw [h.same h.ready.finish h.ready.terminal h.ready.hi (.inr h.high)] at hb
  refine ⟨w++e.q, h.new.concat ha h.ready.finish h.ready.terminal (hv.trans h.high)
    h.ready.hi hw (by rw [hh]; exact hb),?_,?_⟩
  · rw [endpoint_append,hh]
    exact h.finish
  rw [J.back_add a F.top,hh]
  have hm := h.delta
  unfold Ends.base at hm
  linarith [h.back_bound ha hu hv hx hq he]

theorem Replacement.join_front (ha : a ∈ S) (hu : u ≤ a) (hv : a ≤ v)
    (hi : i ∈ J.starts) (hp : Segment (read y 0 a) (J.site i) p)
    (he : adj D (endpoint (J.site i) p)) :
    ∃ j ∈ J.starts, ∃ r, Segment (read z 0 a) (J.site j) r ∧
      endpoint (J.site j) r = endpoint (J.site i) p ∧ J.front a i p ≤ J.front a j r + 3*K := by
  obtain ⟨w,hw,hh,hg⟩ := (h.join (.inr rfl) a ha hu hv _ he).1
  have hf := h.front
  rw [h.same h.ready.initial h.ready.start h.ready.lo (.inl h.low)] at hf
  refine ⟨e.i,h.index,e.p++w, h.new.concat h.ready.initial h.ready.start ha h.ready.lo
    (h.low.trans hu) hf hw,?_,?_⟩
  · rw [endpoint_append]
    exact hh
  rw [J.front_add F.low a]
  have hm := h.delta
  unfold Ends.base at hm
  linarith [h.front_bound ha hu hv hi hp he]


end Nest

end Coordinates

end Response

end
end KPZ
