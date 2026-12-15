module

public import KPZ.NestReplace.Transfer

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

theorem Replacement.retain (ha : a ∈ S) (hb : b ∈ S) (h₀ : 0 ≤ a) (hab : a ≤ b)
    (ht : b ≤ N) (hside : b ≤ u ∨ v ≤ a) (hJ : J.Near y L i w)
    (hp : Part y 0 a b N (J.site i) w x f) :
    ∃ i' w', J.Near z (L+20*K) i' w' ∧ Part z 0 a b N (J.site i') w' x f := by
  obtain ⟨r,s,rfl,hr,rfl,hf,hs⟩ := hp
  obtain ⟨⟨hi,_,he⟩,hl⟩ := hJ
  rw [endpoint_append,endpoint_append] at he
  rw [J.total_middle a b] at hl
  rw [h.same ha hb hab hside] at hf
  rcases hside with hu|hv
  · rw [h.same h.ready.initial ha h₀ (.inl (hab.trans hu))] at hr
    obtain ⟨q,w,rfl,hq,hw⟩ := h.old.split hb h.ready.terminal h.left hu (h.order.trans h.stop) hs
    rw [endpoint_append] at he
    obtain ⟨s,hs,he',hk⟩ := h.new_back hw he
    rw [h.same hb h.left hu (.inl le_rfl)] at hq
    have hs' := h.new.concat hb h.left h.ready.terminal hu (h.order.trans h.stop) hq hs
    have hn := J.pieces h.new h.ready.initial h.ready.terminal ha hb h₀ hab ht hi hr hf
      rfl hs' (by rw [endpoint_append]; exact he')
    refine ⟨i,_,⟨hn,?_⟩,r,q++s,rfl,hr,rfl,hf,hs'⟩
    rw [J.back_add b u] at hl
    rw [J.total_middle a b,J.back_add b u]
    linarith [h.rise,h.k]
  obtain ⟨w,q,rfl,hw,hq⟩ := h.old.split h.ready.initial ha h.right (h.start.trans h.order) hv hr
  obtain ⟨j,hj,p,hp,he',hk⟩ := h.new_front hi hw
  rw [h.same h.right ha hv (.inr le_rfl)] at hq
  rw [h.same hb h.ready.terminal ht (.inr (hv.trans hab))] at hs
  have hr' := h.new.concat h.ready.initial h.right ha (h.start.trans h.order) hv hp
    (show Segment _ _ q by rw [he']; exact hq)
  have htip : endpoint (J.site j) (p++q) = endpoint (J.site i) (w++q) := by
    rw [endpoint_append,endpoint_append,he']
  have hn := J.pieces h.new h.ready.initial h.ready.terminal ha hb h₀ hab ht hj hr'
    (show Segment _ _ f by rw [htip]; exact hf) (by rw [htip]) hs he
  refine ⟨j,_,⟨hn,?_⟩,p++q,s,rfl,hr',htip,hf,hs⟩
  rw [J.front_add v a] at hl
  rw [J.total_middle a b,htip,J.front_add v a]
  linarith [h.rise,h.k]


end Nest

end Coordinates

end Response

end
end KPZ
