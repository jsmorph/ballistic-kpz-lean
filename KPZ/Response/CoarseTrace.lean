module

public import KPZ.Response.OldScores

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

variable {S : Set ℝ} {y z : Input} {i : ℤ} {u v a b K N : ℝ}
    {p q w : List Move} {J : Problem N} {F : Frame} {e : Ends}

structure Trace (J : Problem N) (y : Input) (u v : ℝ) (i : ℤ)
    (p w q : List Move) : Prop where
  start : i ∈ J.starts
  front : Segment (read y 0 u) (J.site i) p
  middle : Segment (read y u v) (endpoint (J.site i) p) w
  back : Segment (read y v N) (endpoint (endpoint (J.site i) p) w) q
  finish : endpoint (endpoint (endpoint (J.site i) p) w) q ∈ J.stops

theorem Trace.admits (h : Trace J y u v i p w q) (hy : Sound S y)
    (h₀ : 0 ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hN : N ∈ S)
    (hs : 0 ≤ u) (huv : u ≤ v) (ht : v ≤ N) : J.Admits y i (p++w++q) :=
  J.pieces hy h₀ hN hu hv hs huv ht h.start h.front h.middle rfl h.back h.finish

theorem trace_of_admits (h : J.Admits y i w) (hy : Sound S y)
    (h₀ : 0 ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hN : N ∈ S)
    (hs : 0 ≤ u) (huv : u ≤ v) (ht : v ≤ N) :
    ∃ p f q, w = p++f++q ∧ Trace J y u v i p f q := by
  obtain ⟨hi,hp,hj⟩ := h
  obtain ⟨r,q,rfl,hr,hq⟩ := hy.split h₀ hN hv (hs.trans huv) ht hp
  obtain ⟨p,f,rfl,h₁,h₂⟩ := hy.split h₀ hv hu hs huv hr
  rw [endpoint_append] at hq
  rw [endpoint_append,endpoint_append] at hj
  exact ⟨p,f,q,rfl,hi,h₁,h₂,hq,hj⟩

theorem Trace.old_or_part (h : Trace J z F.u F.v i p w q)
    (hf : F.Ready S N) (he : Edit S F.u F.v (Band.inner F.t F.c) y z)
    (hw : Witness F S y K J e) (hJ : J.Valid y) :
    J.total i (p++w++q) ≤ J.maximum y ∨
    ∃ a ∈ S, ∃ b ∈ S, F.u ≤ a ∧ a ≤ b ∧ b ≤ F.v ∧
      ∃ x ∈ F.A, ∃ f, Part z F.u a b F.v (endpoint (J.site i) p) w x f ∧
        endpoint x f ∈ F.A ∧ J.total i (p++w++q) ≤ J.maximum y + 4*K + earned a b f := by
  have hp := h.front
  have hq := h.back
  rw [← he.time _ hf.initial _ hf.first hf.first_le (.inl le_rfl)] at hp
  rw [← he.time _ hf.last _ hf.terminal hf.last_le (.inr le_rfl)] at hq
  rcases he.trim hf.first hf.last hf.order h.middle with hold |
    ⟨a,ha,b,hb,h₁,h₂,h₃,r,f,g,rfl,hr,hx,hm,hd,hg,ht⟩
  · exact .inl (hJ.bound i _ (J.pieces he.old hf.initial hf.terminal hf.first hf.last
      hf.first_le hf.order hf.last_le h.start hp hold rfl hq h.finish))
  refine .inr ⟨a,ha,b,hb,h₁,h₂,h₃,_,hx,f,ht,hd,?_⟩
  have hh := h.finish
  rw [endpoint_append,endpoint_append] at hq hh
  have hp' := he.old.concat hf.initial hf.first ha hf.first_le h₁ hp hr
  have hq' := he.old.concat hb hf.last hf.terminal h₃ hf.last_le hg hq
  have hb' := hw.outside_bound hf he.old hJ ha hb h₁ h₂ h₃ h.start hp'
    (by rw [endpoint_append]; exact hf.subset hx) (hf.subset hd) hq'
    (by rwa [endpoint_append])
  rw [J.front_add F.u a,J.back_add b F.v] at hb'
  rw [J.total_middle F.u F.v,earned_append F.u b F.v,earned_append F.u a b,
    endpoint_append,endpoint_append]
  linarith

def Frame.V (F : Frame) (S : Set ℝ) (z : Input) := value S z F.u F.v F.A

structure Success (F : Frame) (S : Set ℝ) (K H L : ℝ) (y z : Input) : Prop where
  edit : Edit S F.u F.v (Band.inner F.t F.c) y z
  pos : 0 < K
  high : 200*K ≤ H
  bound : H ≤ L
  gain : z ∈ Band.high F.u F.v (Band.inner F.t F.c) H
  margin : Margin S F.B F.u F.v (spatialWidth F.t) L z
  common : Band.common F.u F.v F.B (H-100*K) z

variable {H L : ℝ}

theorem Success.control (h : Success F S K H L y z) (hf : F.Ready S N)
    (hw : Witness F S y K J e) (hJ : J.Valid y) :
    Control S y z F.t F.c F.u F.v L :=
  hw.control hf hJ h.edit (by linarith [h.pos,h.high,h.bound])
    (by linarith [h.pos,h.high,h.bound]) h.margin

theorem Success.range (h : Success F S K H L y z) (hf : F.Ready S N)
    (hw : Witness F S y K J e) (hJ : J.Valid y) : H ≤ F.V S z ∧ F.V S z ≤ L :=
  (h.control hf hw hJ).value_range h.gain hf.grid hf.order

theorem Success.estimate (h : Success F S K H L y z) (hf : F.Ready S N)
    (hw : Witness F S y K J e) (hJ : J.Valid y) (hp : Trace J z F.u F.v i p w q) :
    J.total i (p++w++q) ≤ J.maximum y + F.V S z + 4*K ∧
    (J.maximum y + H - 15*K ≤ J.total i (p++w++q) →
      Crosses S z F.u F.v F.B (H-100*K) (endpoint (J.site i) p) w) := by
  rcases hp.old_or_part hf h.edit hw hJ with h₀|
    ⟨a,ha,b,hb,h₁,h₂,h₃,x,hx,f,hr,he,hs⟩
  · have hv := (h.range hf hw hJ).1
    exact ⟨by linarith [h.high,h.pos],fun he => by exfalso; linarith [h.high,h.pos]⟩
  have hc := h.control hf hw hJ
  have hv : earned a b f ≤ F.V S z :=
    hc.cap_core.value a ha b hb h₁ h₂ h₃ x hx f hr.middle he
  refine ⟨by linarith,?_⟩
  intro hm
  have hg : 0 ≤ earned a b f := by linarith [h.high,h.pos]
  exact ⟨a,ha,b,hb,h₁,h₂,h₃,x,f,hr,
    (hc.excursion ha hb h₁ h₂ h₃ hx hr.middle he).2 hg,by linarith [h.pos]⟩

theorem Success.upper (h : Success F S K H L y z) (hf : F.Ready S N)
    (hw : Witness F S y K J e) (hJ : J.Valid y) (hJ' : J.Valid z) :
    J.maximum z ≤ J.maximum y + F.V S z + 4*K := by
  obtain ⟨i,w,hp,he⟩ := hJ'.attained
  obtain ⟨p,f,q,rfl,ht⟩ := trace_of_admits hp h.edit.new hf.initial hf.first hf.last
    hf.terminal hf.first_le hf.order hf.last_le
  exact he.le.trans (h.estimate hf hw hJ ht).1

end Coarse

end Coordinates

end Response

end
end KPZ
