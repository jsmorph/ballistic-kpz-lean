module

public import KPZ.Response.AnnulusTrack
public import KPZ.Response.CoarseTrace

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

structure Sampled (S : Set ℝ) (y : Input) : Prop extends Coarse.Sound S y where
  depth : ∀ a ∈ S, ∀ b ∈ S, ∀ i, FiniteDepth (read y a b) i

variable {S : Set ℝ} {y : Input} {a b d N L : ℝ} {i j k x : ℤ}
    {w f g : List Move} {J : Coarse.Problem N}

theorem sampled (hS : S.Countable) : ∀ᵐ y ∂law, Sampled (Band.cuts S) y := by
  filter_upwards [Coarse.sound hS,depth_ae (cuts_countable hS)] with _ h h' using ⟨h,h'⟩

theorem Sampled.cost (h : Sampled S y) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b)
    (hw : Segment (read y a b) i w) (he : endpoint i w = j) :
    passageScore i j (read y a b) ≠ ⊥ ∧
    Q0 (duration a b) i j (read y a b) ≤ -earned a b w := by
  obtain ⟨B,hB⟩ := hw.exists
  obtain ⟨l,hl,hl'⟩ := score_above ((Reversal.score_threshold (h.depth a ha b hb i)).mpr
    ⟨B,w,hB,he,le_rfl⟩)
  refine ⟨by rw [hl]; exact WithBot.coe_ne_bot,?_⟩
  rw [Q0,score0_eq hl,span hab,earned]
  linarith only [show (score w:ℝ) ≤ l from Nat.cast_le.mpr hl']

theorem Sampled.best (h : Sampled S y) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b)
    (hw : passageScore i j (read y a b) ≠ ⊥) :
    ∃ w, Segment (read y a b) i w ∧ endpoint i w = j ∧
      Q0 (duration a b) i j (read y a b) = -earned a b w := by
  obtain ⟨l,hl⟩ := WithBot.ne_bot_iff_exists.mp hw
  obtain ⟨w,hs,he,hw⟩ := Segment.attained (h.reg.consistent a b) (h.depth a ha b hb i) hl.symm
  refine ⟨w,hs,he,?_⟩
  rw [Q0,score0_eq hl.symm,span hab,earned,hw]
  ring

def Stop (y : Input) (a : ℝ) (x : ℤ) (w : List Move) (i : ℤ) :=
  ∃ p q, w = p++q ∧ Segment (read y 0 a) x p ∧ endpoint x p = i

theorem Stop.unique (h : Stop y a x w i) (h' : Stop y a x w j) : i = j := by
  obtain ⟨p,q,rfl,hp,rfl⟩ := h
  obtain ⟨f,g,he,hf,rfl⟩ := h'
  obtain ⟨_,hp,hf⟩ := (hp.and hf).exists
  exact congrArg _ (Exposure.matching_prefix hp hf he).1

theorem Sampled.stop (h : Sampled S y) (h₀ : 0 ∈ S) (ha : a ∈ S) (hN : N ∈ S)
    (hs : 0 ≤ a) (ht : a ≤ N) (hw : Segment (read y 0 N) x w) :
    ∃ i, Stop y a x w i := by
  obtain ⟨p,q,rfl,hp,_⟩ := h.split h₀ hN ha hs ht hw
  exact ⟨_,p,q,rfl,hp,rfl⟩

theorem Sampled.portion (h : Sampled S y) (h₀ : 0 ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hN : N ∈ S) (hs : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ N)
    (hw : J.Admits y i w) (hj : Stop y a (J.site i) w j) (hk : Stop y b (J.site i) w k) :
    ∃ p f q, w = p++f++q ∧ Coarse.Trace J y a b i p f q ∧
      endpoint (J.site i) p = j ∧ endpoint j f = k := by
  obtain ⟨p,f,q,rfl,he⟩ := Coarse.trace_of_admits hw h.toSound h₀ ha hb hN hs hab ht
  have h₁ := hj.unique ⟨p,f++q,List.append_assoc ..,he.front,rfl⟩
  have h₂ := h.concat h₀ ha hb hs hab he.front he.middle
  refine ⟨p,f,q,rfl,he,h₁.symm,?_⟩
  rw [h₁]
  exact (hk.unique ⟨p++f,q,rfl,h₂,endpoint_append ..⟩).symm

theorem Sampled.trace_cost (h : Sampled S y) (h₀ : 0 ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hN : N ∈ S) (hs : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ N)
    (hJ : J.Valid y) (hw : J.Near y L i (f++w++g)) (he : Coarse.Trace J y a b i f w g)
    (hj : endpoint (J.site i) f = j) (hk : endpoint j w = k) :
    -earned a b w ≤ Q0 (duration a b) j k (read y a b) + L := by
  subst j k
  have hh := (h.cost ha hb hab he.middle rfl).1
  obtain ⟨w',hs',he',hw'⟩ := h.best ha hb hab hh
  have h₁ := hJ.pieces h.toSound h₀ hN ha hb hs hab ht he.start he.front hs' he' he.back he.finish
  have h₂ := hw.2
  rw [J.total_middle a b] at h₂
  linarith only [h₁,h₂,hw']

theorem Sampled.arc {r : ℝ≥0} {o : ℤ} (h : Sampled S y) (h₀ : 0 ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (hN : N ∈ S)
    (hs : 0 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (ht : d ≤ N)
    (hJ : J.Valid y) (hw : J.Near y L i w) (hL : L ≤ beta r)
    (hj : Stop y a (J.site i) w j) (hk : Stop y b (J.site i) w k) (ho : Stop y d (J.site i) w o) :
    Arc r a b d j k o y := by
  obtain ⟨p,f,q,rfl,he,rfl,rfl⟩ := h.portion h₀ ha hd hN hs (hab.trans hbd) ht hw.1 hj ho
  have hh := h.trace_cost h₀ ha hd hN hs (hab.trans hbd) ht hJ hw he rfl rfl
  obtain ⟨u,v,rfl,hu,hv⟩ := h.split ha hd hb hab hbd he.middle
  have hp := h.concat h₀ ha hb hs hab he.front hu
  have h₁ := hk.unique ⟨p++u,v++q,by simp,hp,endpoint_append ..⟩
  rw [h₁,endpoint_append]
  obtain ⟨h₂,h₃⟩ := h.cost ha hb hab hu rfl
  obtain ⟨h₄,h₅⟩ := h.cost hb hd hbd hv rfl
  rw [endpoint_append,earned_append a b d] at hh
  exact ⟨h₂,h₄,by linarith only [h₃,h₅,hh,hL]⟩

end Annulus

end Coordinates

end Response

end
end KPZ
