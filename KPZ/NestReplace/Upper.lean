module

public import KPZ.NestReplace.Trim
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

theorem Replacement.upper : J.maximum z ≤ e.base J F + 10*K := by
  obtain ⟨i,w,hAdm,he⟩ := h.valid'.attained
  obtain ⟨p,w,q,rfl,ht⟩ := trace_of_admits hAdm h.new h.ready.initial h.left h.right
    h.ready.terminal h.start h.order h.stop
  rw [he]
  have hp := ht.front
  have hq := ht.back
  rw [← h.same h.ready.initial h.left h.start (.inl le_rfl)] at hp
  rw [← h.same h.right h.ready.terminal h.stop (.inr le_rfl)] at hq
  rcases trim h.new h.old h.eq.symm h.left h.right h.order ht.middle with hold |
    ⟨a,ha,b,hb,h₁,h₂,h₃,r,f,g,rfl,_,hr,hx,hm,hd,_,hg⟩
  · have hb := h.valid.bound i _ (J.pieces h.old h.ready.initial h.ready.terminal
      h.left h.right h.start h.order h.stop ht.start hp hold rfl hq ht.finish)
    exact hb.trans (by linarith [h.delta,h.k])
  have hh := ht.finish
  rw [endpoint_append,endpoint_append] at hq hh
  have hp' := h.old.concat h.ready.initial h.left ha h.start h₁ hp hr
  have hq' := h.old.concat hb h.right h.ready.terminal h₃ h.stop hg hq
  have hb' := h.outside ha hb h₁ h₂ h₃ ht.start hp'
    (by rw [endpoint_append]; exact hx) hd hq' (by rwa [endpoint_append])
  have hc := h.cap a ha b hb h₁ h₂ h₃ _ _ hx hm
  rw [J.front_add u a,J.back_add b v] at hb'
  rw [J.total_middle u v,earned_append u b v,earned_append u a b,
    endpoint_append,endpoint_append]
  linarith [h.k]

theorem Replacement.rise : J.maximum z ≤ J.maximum y + 11*K :=
  by linarith [h.upper,(abs_le.mp h.budget).1]


end Nest

end Coordinates

end Response

end
end KPZ
