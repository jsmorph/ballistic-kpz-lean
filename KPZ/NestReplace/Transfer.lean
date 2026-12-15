module

public import KPZ.NestReplace.Upper
public import KPZ.NestReplace.Join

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

theorem Replacement.new_back (hp : Segment (read y u N) x w) (he : endpoint x w ∈ J.stops) :
    ∃ s, Segment (read z u N) x s ∧ endpoint x s ∈ J.stops ∧
      J.back u x w ≤ J.back u x s + 3*K := by
  obtain ⟨w,q,rfl,hw,hq⟩ := h.old.split h.left h.ready.terminal h.right h.order h.stop hp
  rw [endpoint_append] at he
  rcases trim h.old h.new h.eq h.left h.right h.order hw with hold |
    ⟨a,ha,b,hb,h₁,h₂,h₃,r,f,g,rfl,_,hr,hx,hm,_,hg,_⟩
  · rw [h.same h.right h.ready.terminal h.stop (.inr le_rfl)] at hq
    exact ⟨w++q,h.new.concat h.left h.right h.ready.terminal h.order h.stop hold hq,
      by rwa [endpoint_append],by linarith [h.k]⟩
  rw [endpoint_append,endpoint_append] at hq he
  have hs := h.old.concat hb h.right h.ready.terminal h₃ h.stop hg hq
  have hf := h.old.concat ha hb h.ready.terminal h₂ (h₃.trans h.stop) hm hs
  obtain ⟨s,hs,he',hk⟩ := h.join_back ha h₁ (h₂.trans h₃) hx hf
    (by rw [endpoint_append,endpoint_append]; exact he)
  refine ⟨r++s,h.new.concat h.left ha h.ready.terminal h₁ ((h₂.trans h₃).trans h.stop) hr hs,
    by rwa [endpoint_append],?_⟩
  simp only [List.append_assoc]
  rw [J.back_add u a,J.back_add u a x r s]
  linarith

theorem Replacement.new_front (hi : i ∈ J.starts) (h₀ : Segment (read y 0 v) (J.site i) w) :
    ∃ j ∈ J.starts, ∃ s, Segment (read z 0 v) (J.site j) s ∧
      endpoint (J.site j) s = endpoint (J.site i) w ∧ J.front v i w ≤ J.front v j s + 3*K := by
  obtain ⟨p,w,rfl,hp,hw⟩ := h.old.split h.ready.initial h.right h.left h.start h.order h₀
  rcases trim h.old h.new h.eq h.left h.right h.order hw with hold |
    ⟨a,ha,b,hb,h₁,h₂,h₃,r,f,g,rfl,hr,_,_,hm,hd,_,hg⟩
  · rw [h.same h.ready.initial h.left h.start (.inl le_rfl)] at hp
    exact ⟨i,hi,p++w,h.new.concat h.ready.initial h.left h.right h.start h.order hp hold,
      rfl,by linarith [h.k]⟩
  have hs := h.old.concat h.ready.initial h.left ha h.start h₁ hp hr
  have hf := h.old.concat h.ready.initial ha hb (h.start.trans h₁) h₂ hs
    (show Segment _ _ f by rw [endpoint_append]; exact hm)
  obtain ⟨j,hj,s,hs,he,hk⟩ := h.join_front hb (h₁.trans h₂) h₃ hi hf
    (by rw [endpoint_append,endpoint_append]; exact hd)
  rw [endpoint_append,endpoint_append] at he
  refine ⟨j,hj,s++g,h.new.concat h.ready.initial hb h.right ((h.start.trans h₁).trans h₂) h₃
    hs (by rw [he]; exact hg),?_,?_⟩
  · simp only [endpoint_append,he]
  rw [← List.append_assoc,← List.append_assoc,J.front_add b v,J.front_add b v j]
  linarith


end Nest

end Coordinates

end Response

end
end KPZ
