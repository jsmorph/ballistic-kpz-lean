module

public import KPZ.Response.CoarseGain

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

variable {S : Set ℝ} {y z : Input} {K K' H L N : ℝ} {J P : Problem N}
    {F G : Frame} {e : Ends} {p : List Move}

theorem Witness.retain (h : Witness G S y K J e)
    (hy : Adds y z) (hz : Regular z) (hk : K ≤ K')
    (hg : J.maximum z + 2*K ≤ J.maximum y + 2*K')
    (hp : Segment (read z 0 G.low) (J.site e.i) p) (hl : Lift (J.site e.i) e.p p) :
    ∃ q, Witness G S z K' J ⟨e.i,p,e.z,q⟩ := by
  obtain ⟨q,hq,hr⟩ := hy.one hz h.back
  refine ⟨q,h.start,hp,hq,?_,?_,?_⟩
  · change endpoint e.z q ∈ J.stops
    rw [hr.endpoint_eq]
    exact h.finish
  · have hb := h.budget
    simp only [Ends.base,Problem.front,Problem.back,hr.endpoint_eq] at hb ⊢
    linarith [hl.earned_le 0 G.low,hr.earned_le G.top N]
  · simpa only [Ends.tip,hl.endpoint_eq] using h.links.lift hy hz hk

theorem Success.retain (h : Success F S K H L y z) (hf : F.Ready S N)
    (hy : y ∈ Event F S K J P) (hJ : J.Valid y) (hJ' : J.Valid z)
    (hP : P.Valid y) (hP' : P.Valid z) (hk : L + 6*K ≤ 2*K')
    (hg : y ∈ Event G S K J P) : z ∈ Event G S K' J P := by
  obtain ⟨_,_,h₁,h₂,_⟩ := hy
  obtain ⟨e,f,he,hh,ha⟩ := hg
  obtain ⟨p,q,hp,hq,hn,hl,hr⟩ :=
    h.edit.add.pair h.edit.new.reg he.front hh.front ha
  have hk' : K ≤ K' := by linarith [h.high,h.bound,h.pos]
  obtain ⟨r,he'⟩ := he.retain h.edit.add h.edit.new.reg hk'
    (by linarith [h.increase hf h₁ hJ hJ']) hp hl
  obtain ⟨s,hf'⟩ := hh.retain h.edit.add h.edit.new.reg hk'
    (by linarith [h.increase hf h₂ hP hP']) hq hr
  exact ⟨_,_,he',hf',hn⟩

theorem Survives.mono {a b : ℝ} (h : Survives b K J P y) (hy : Sound S y)
    (h₀ : 0 ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hs : 0 ≤ a) (hab : a ≤ b) :
    Survives a K J P y := by
  obtain ⟨i,p,q,j,r,s,hp,hr,hi,hj,hn⟩ := h
  obtain ⟨p₁,p₂,rfl,h₁,h₂⟩ := hy.split h₀ hb ha hs hab hp
  obtain ⟨r₁,r₂,rfl,h₃,h₄⟩ := hy.split h₀ hb ha hs hab hr
  rw [List.append_assoc] at hi hj
  exact ⟨i,p₁,p₂++q,j,r₁,r₂++s,h₁,h₃,hi,hj,hn.left hy h₀ ha hb hs hab h₂ h₄⟩

theorem Survives.trace (h : Survives F.v K J P y) (hf : F.Ready S N) (hy : Sound S y) :
    ∃ i p w q j r t s,
      Trace J y F.u F.v i p w q ∧ Trace P y F.u F.v j r t s ∧
      J.Near y K i (p++w++q) ∧ P.Near y K j (r++t++s) ∧
      Apart (read y F.u F.v) (endpoint (J.site i) p) w (endpoint (P.site j) r) t := by
  obtain ⟨i,p,q,j,r,s,hp,hr,hi,hj,hn⟩ := h
  obtain ⟨p,w,rfl,h₁,h₂⟩ := hy.split hf.initial hf.last hf.first hf.first_le hf.order hp
  obtain ⟨r,t,rfl,h₃,h₄⟩ := hy.split hf.initial hf.last hf.first hf.first_le hf.order hr
  have h₀ := hf.first_le.trans hf.order
  have hq := hy.suffix hf.initial hf.last hf.terminal h₀ hf.last_le hi.1.2.1 hp
  have hs := hy.suffix hf.initial hf.last hf.terminal h₀ hf.last_le hj.1.2.1 hr
  have he := hi.1.2.2
  have he' := hj.1.2.2
  simp only [endpoint_append] at hq hs he he'
  exact ⟨i,p,w,q,j,r,t,s,⟨hi.1.1,h₁,h₂,hq,he⟩,⟨hj.1.1,h₃,h₄,hs,he'⟩,
    hi,hj,hn.right hy hf.initial hf.first hf.last hf.first_le hf.order h₁ h₃⟩

theorem Success.kill (h : Success F S K H L y z) (hf : F.Ready S N)
    (hy : y ∈ Event F S K J P) (hJ : J.Valid y) (hJ' : J.Valid z)
    (hP : P.Valid y) (hP' : P.Valid z) :
    ¬ Survives F.v (10*K) J P z := by
  intro hn
  obtain ⟨_,_,h₁,h₂,_⟩ := hy
  obtain ⟨_,_,_,_,_,_,_,_,hp,hq,hi,hj,ha⟩ := hn.trace hf h.edit.new
  exact (h.crosses hf h₁ hJ hJ' hp hi).meeting (h.crosses hf h₂ hP hP' hq hj)
    h.edit.new hf.first hf.last h.common ha

end Coarse

end Coordinates

end Response

end
end KPZ
