module

public import KPZ.Response.AnnulusCorridor

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open Band

variable {g : Ratio} {r : ℝ≥0} {x i j k z o : ℤ} {R M Y Q L a b d N : ℝ}
    {S : Set ℝ} {y : Input} {w f u v : List Move} {J : Coarse.Problem N}

theorem Sampled.visits_at (h : Sampled S y) (h₀ : 0 ∈ S) (ha : a ∈ S)
    (hb : b ∈ S) (hd : d ∈ S) (hs : 0 ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (hu : Segment (read y 0 a) z u) (hw : Segment (read y a d) (endpoint z u) w)
    (hk : Stop y b z (u++w++v) k) : visits (endpoint z u) w k := by
  obtain ⟨p,q,rfl,hp,_⟩ := h.split ha hd hb hab hbd hw
  have hh := hk.unique ⟨u++p,q++v,by simp,h.concat h₀ ha hb hs hab hu hp,endpoint_append ..⟩
  exact ⟨p,q,rfl,hh.symm⟩

theorem Zone.Corridor.near (h : (g.zone S r i x).Corridor r R M Q y)
    (h₀ : 0 ∈ S) (hN : N ∈ S) (hL : L ≤ beta r)
    (hs : (g.zone S r i x).Span a d) (ha : 0 ≤ a) (hd : d ≤ N) (hr : (r:ℝ) ≤ d-a)
    (hJ : J.Valid y) (hw : J.Near y L z w)
    (hj : Stop y a (J.site z) w j) (ho : Stop y d (J.site z) w o)
    (hj' : distanceAt r x j ≤ R) (ho' : distanceAt r x o ≤ R)
    (hb : b ∈ S) (hab : a ≤ b) (hbd : b ≤ d) (hk : Stop y b (J.site z) w k) :
    distanceAt r x k ≤ M := by
  have hy : Sampled S y := h.sample
  obtain ⟨u,f,v,rfl,he,rfl,rfl⟩ := hy.portion h₀ hs.left hs.right hN ha hs.time.le hd hw.1 hj ho
  obtain ⟨_,_,hh⟩ := h.child hs hr hj' ho'
  have hc := hy.trace_cost h₀ hs.left hs.right hN ha hs.time.le hd hJ hw he rfl rfl
  exact hh he.middle rfl (hc.trans (add_le_add le_rfl hL))
    (hy.visits_at h₀ hs.left hb hs.right ha hab hbd he.front he.middle hk)

theorem Zone.Corridor.witness (h : (g.zone S r i x).Corridor r R M Q y)
    (hf : (frame Q r i x).Ready S N) (hQ : 4 ≤ Q) (hr : 0 < r) (hL : L ≤ beta r)
    (hJ : J.Valid y) (hw : J.Near y L z w)
    (hs : (g.zone S r i x).Span a d) (ha : 0 ≤ a) (hd : d ≤ N) (hr' : (r:ℝ) ≤ d-a)
    (hu : a ≤ (frame Q r i x).low) (hv : (frame Q r i x).top ≤ d)
    (hj : Stop y a (J.site z) w j) (ho : Stop y d (J.site z) w o)
    (hj' : distanceAt r x j ≤ R) (ho' : distanceAt r x o ≤ R) :
    ∃ e, Coarse.Witness (frame Q r i x) S y (Q*beta r) J e ∧
      e.i = z ∧ ∃ p, w = e.p++p := by
  let F := frame Q r i x
  have ht := g.frame_span hr hf
  have hy : Sampled S y := h.sample
  obtain ⟨p,f,q,rfl,he⟩ := Coarse.trace_of_admits hw.1 hy.toSound hf.initial hf.start hf.finish
    hf.terminal hf.lo ht.time.le hf.hi
  have h₁ := h.near hf.initial hf.terminal hL hs ha hd hr' hJ hw hj ho hj' ho'
    hf.start hu (ht.time.le.trans hv) ⟨p,f++q,List.append_assoc ..,he.front,rfl⟩
  have h₂ := h.near hf.initial hf.terminal hL hs ha hd hr' hJ hw hj ho hj' ho'
    hf.finish (hu.trans ht.time.le) hv ⟨p++f,q,rfl,hy.concat hf.initial hf.start hf.finish
      hf.lo ht.time.le he.front he.middle,endpoint_append ..⟩
  let e : Coarse.Ends := ⟨z,p,endpoint (endpoint (J.site z) p) f,q⟩
  refine ⟨e,⟨he.start,he.front,he.back,he.finish,?_,h.frame_links hr hf h₁ h₂⟩,
    rfl,f++q,List.append_assoc ..⟩
  have h₃ := h.cap ht h₁ he.middle
  have h₄ := hw.2
  rw [J.total_middle F.low F.top] at h₄
  change J.maximum y ≤ J.front F.low z p + J.back F.top (endpoint (endpoint (J.site z) p) f) q +
    2*(Q*beta r)
  have h₅ : beta r ≤ Q*beta r := le_mul_of_one_le_left (beta_pos r).le (by linarith)
  unfold F at *
  linarith only [h₃,h₄,h₅,hL]

theorem front_split (hy : Coarse.Sound S y) (h₀ : 0 ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hs : 0 ≤ a) (ht : a ≤ b) (hu : Segment (read y 0 a) z u)
    (hw : Segment (read y 0 b) z w) (he : w++f = u++v) :
    ∃ p, w = u++p ∧ Segment (read y a b) (endpoint z u) p := by
  obtain ⟨q,p,rfl,hq,hp⟩ := hy.split h₀ hb ha hs ht hw
  rw [List.append_assoc] at he
  obtain ⟨_,h₁,h₂⟩ := (hq.and hu).exists
  have hh := (Exposure.matching_prefix h₁ h₂ he).1
  subst q
  exact ⟨p,rfl,hp⟩

theorem apart_before {P : Coarse.Problem N} {c : ℤ} {F : Coarse.Frame}
    {e₁ e₂ : Coarse.Ends} {U : Set ℝ} (hy : Coarse.Sound U y)
    (h₀ : 0 ∈ U) (ha : F.low ∈ U) (hb : b ∈ U) (hs : 0 ≤ F.low) (ht : F.low ≤ b)
    (h₁ : Coarse.Witness F S y L J e₁) (h₂ : Coarse.Witness F S y L P e₂)
    (hp : Segment (read y 0 b) (J.site z) w) (hq : Segment (read y 0 b) (P.site c) u)
    (he : e₁.i = z) (he' : e₂.i = c) (hw : ∃ p, w++f = e₁.p++p) (hu : ∃ q, u++v = e₂.p++q)
    (hn : Coarse.Apart (read y 0 b) (J.site z) w (P.site c) u) :
    Coarse.Apart (read y 0 F.low) (J.site e₁.i) e₁.p (P.site e₂.i) e₂.p := by
  subst z c
  obtain ⟨_,rfl,hf⟩ := front_split hy h₀ ha hb hs ht h₁.front hp hw.choose_spec
  obtain ⟨_,rfl,hg⟩ := front_split hy h₀ ha hb hs ht h₂.front hq hu.choose_spec
  exact hn.left hy h₀ ha hb hs ht hf hg

end Annulus

end Coordinates

end Response

end
end KPZ
