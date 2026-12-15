module

public import KPZ.Response.CoarseRetain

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

variable {S : Set ℝ} {y z : Input} {K H L N : ℝ} {J P : Problem N}
    {F G : Frame} {x i : ℤ} {p w q : List Move}

def Stops (F : Frame) (K : ℝ) (J P : Problem N) (z : Input) :=
  Survives F.low (10*K) J P z ∧ ¬ Survives F.v (10*K) J P z

def Confined (F : Frame) (K : ℝ) (J : Problem N) (z : Input) :=
  ∃ i p w q, Trace J z F.low F.top i p w q ∧ J.Near z (10*K) i (p++w++q) ∧
    inside F.D (endpoint (J.site i) p) w

def Required (F : Frame) (K : ℝ) (J : Problem N) (z : Input) :=
  ∀ i p w q, Trace J z F.u F.v i p w q → J.Near z (10*K) i (p++w++q) →
    Hits F.B (endpoint (J.site i) p) w

def Output (F : Frame) (K : ℝ) (J P : Problem N) : Set Input :=
  {z | Stops F K J P z ∧ Confined F K J z ∧ Required F K J z}

theorem Crosses.hits (h : Crosses S z F.u F.v F.B H x w) : Hits F.B x w := by
  obtain ⟨_,_,_,_,_,_,_,i,f,hp,hi,_⟩ := h
  obtain ⟨r,s,rfl,_,he,_⟩ := hp
  exact ⟨i,hi.start,r,f++s,List.append_assoc ..,he⟩

theorem Success.output (h : Success F S K H L y z) (hf : F.Ready S N)
    (hy : y ∈ Event F S K J P) (hJ : J.Valid y) (hJ' : J.Valid z)
    (hP : P.Valid y) (hP' : P.Valid z) : z ∈ Output F K J P := by
  have hk := h.kill hf hy hJ hJ' hP hP'
  obtain ⟨e,f,h₁,h₂,ha⟩ := hy
  obtain ⟨w,hw,hi,hn⟩ := h.near hf h₁ hJ hJ'
  obtain ⟨t,ht,_,hm⟩ := h.near hf h₂ hP hP'
  rw [h.edit.time _ hf.initial _ hf.start hf.lo (.inl F.before)] at ha
  refine ⟨⟨?_,hk⟩,⟨_,_,_,_,hw,hn,hi⟩,fun _ _ _ _ hp hq =>
    (h.crosses hf h₁ hJ hJ' hp hq).hits⟩
  rw [List.append_assoc] at hn hm
  exact ⟨e.i,e.p,w++e.q,f.i,f.p,t++f.q,hw.front,ht.front,hn,hm,ha⟩

theorem Trace.restrict (h : Trace J z F.low F.top i p w q)
    (hf : F.Ready S N) (hg : G.Ready S N) (hz : Sound S z)
    (ha : F.low ≤ G.u) (hb : G.v ≤ F.top)
    (hi : inside F.D (endpoint (J.site i) p) w) :
    ∃ r t s, Trace J z G.u G.v i r t s ∧ p++w++q = r++t++s ∧
      inside F.D (endpoint (J.site i) r) t := by
  have hm := h.middle
  have he := h.finish
  have hq := h.back
  obtain ⟨l,g,rfl,hl,hg'⟩ := hz.split hf.start hf.finish hg.first ha
    (hg.order.trans hb) hm
  obtain ⟨t,f,rfl,ht,hf'⟩ := hz.split hg.first hf.finish hg.last hg.order hb hg'
  simp only [endpoint_append] at he hq
  have hr := hz.concat hf.initial hf.start hg.first hf.lo ha h.front hl
  have hs := hz.concat hg.last hf.finish hf.terminal hb hf.hi hf' hq
  refine ⟨p++l,t,f++q,⟨h.start,hr,?_,?_,?_⟩,by simp,?_⟩
  · rwa [endpoint_append]
  · rwa [endpoint_append]
  · simpa only [endpoint_append] using he
  · rw [endpoint_append]
    exact hi.append.2.append.1

def Linked (F G : Frame) :=
  G.u ≤ F.u + 3*F.t ∧ F.u ≤ G.u + 3*G.t ∧ ¬ Disjoint F.D G.D

theorem Linked.symm (h : Linked F G) : Linked G F :=
  ⟨h.2.1,h.1,fun hd => h.2.2 hd.symm⟩

theorem Stops.order (h : Stops F K J P z) (h' : Stops G K J P z)
    (hf : F.Ready S N) (hg : G.Ready S N) (hz : Sound S z) :
    G.low < F.v := by
  by_contra! hn
  exact h.2 (h'.1.mono hz hf.initial hf.last hg.start (hf.first_le.trans hf.order) hn)

theorem linked_of_le (hf : F.Ready S N) (hg : G.Ready S N) (ht : F.t = G.t)
    (hz : Sound S z) (he : z ∈ Output F K J P) (he' : z ∈ Output G K J P) (h : F.u ≤ G.u) :
    Linked F G := by
  obtain ⟨hs,⟨i,p,w,q,hp,hn,hi⟩,_⟩ := he
  obtain ⟨hs',_,hr⟩ := he'
  have hl := hs.order hs' hf hg hz
  have ht' : (F.t : ℝ) = G.t := by rw [ht]
  unfold Frame.low at hl
  have hb : G.u ≤ F.u + 3*F.t := by linarith [hf.width]
  have hv : G.v ≤ F.top := by unfold Frame.top; linarith [hg.width]
  obtain ⟨r,t,s,hr',ha,hi'⟩ := hp.restrict hf hg hz (F.before.trans h) hv hi
  rw [ha] at hn
  obtain ⟨x,hx,hv'⟩ := hr _ _ _ _ hr' hn
  exact ⟨hb,by linarith [G.t.coe_nonneg],fun hd =>
    Finset.disjoint_left.mp hd (hv'.mem hi') (hg.fits hx)⟩

theorem linked (hf : F.Ready S N) (hg : G.Ready S N) (ht : F.t = G.t) (hz : Sound S z)
    (he : z ∈ Output F K J P) (he' : z ∈ Output G K J P) : Linked F G := by
  rcases le_total F.u G.u with h|h
  · exact linked_of_le hf hg ht hz he he' h
  exact (linked_of_le hg hf ht.symm hz he' he h).symm

end Coarse

end Coordinates

end Response

end
end KPZ
