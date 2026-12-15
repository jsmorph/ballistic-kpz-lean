module

public import KPZ.Response.CoarseTrace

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

variable {S : Set ℝ} {y z : Input} {x d i : ℤ} {K K' H L N a b : ℝ}
    {J : Problem N} {F : Frame} {e : Ends} {D : Box} {w p q : List Move}

theorem Connects.lift (h : Connects y K D a b x d) (hy : Adds y z)
    (hz : Regular z) (hk : K ≤ K') : Connects z K' D a b x d := by
  obtain ⟨w,hw,he,hi,hs⟩ := h
  obtain ⟨f,hf,hg⟩ := hy.one hz hw
  exact ⟨f,hf,hg.endpoint_eq.trans he,hg.confines _ hi,
    (neg_le_neg hk).trans (hs.trans (hg.earned_le _ _))⟩

theorem Links.lift (h : Links F S y K x d) (hy : Adds y z)
    (hz : Regular z) (hk : K ≤ K') : Links F S z K' x d := by
  intro a ha hu hv i hi
  obtain ⟨h₁,h₂⟩ := h a ha hu hv i hi
  exact ⟨h₁.lift hy hz hk,h₂.lift hy hz hk⟩

theorem Links.combine (h : Links F S z K x d) (hf : F.Ready S N) (hz : Sound S z)
    (ha : a ∈ S) (hb : b ∈ S) (hu : F.u ≤ a) (hab : a ≤ b) (hv : b ≤ F.v)
    (hi : i ∈ F.B) (hw : Segment (read z a b) i w) (he : endpoint i w ∈ F.B)
    (hd : inside F.B i w) :
    ∃ f, Segment (read z F.low F.top) x f ∧ endpoint x f = d ∧
      inside F.D x f ∧ earned a b w - 2*K ≤ earned F.low F.top f := by
  obtain ⟨p,hp,hr,h₁,h₂⟩ := (h a ha hu (hab.trans hv) i hi).1
  obtain ⟨q,hq,hs,h₃,h₄⟩ := (h b hb (hu.trans hab) hv _ he).2
  subst i
  have h₅ := hz.concat hf.start ha hb (F.before.trans hu) hab hp hw
  have h₆ : inside F.D (endpoint x p) w :=
    inside.of_visits fun _ h' => hf.fits (h'.mem hd)
  refine ⟨p++w++q,hz.concat hf.start hb hf.finish ((F.before.trans hu).trans hab)
    (hv.trans hf.after) h₅ (by rwa [endpoint_append]),by rwa [endpoint_append,endpoint_append],
    inside_join (inside_join h₁ h₆) (by rwa [endpoint_append]),?_⟩
  rw [earned_append F.low b F.top,earned_append F.low a b]
  linarith

theorem Success.path (h : Success F S K H L y z) (hf : F.Ready S N)
    (hw : Witness F S y K J e) (hJ : J.Valid y) :
    ∃ w, Trace J z F.low F.top e.i e.p w e.q ∧ inside F.D (e.tip J) w ∧
      J.maximum y + F.V S z - 5*K ≤ J.total e.i (e.p++w++e.q) := by
  have h₀ := (h.range hf hw hJ).1
  have hk : 0 ≤ F.V S z-K := by linarith [h.high,h.pos]
  obtain ⟨a,ha,b,hb,hu,hab,hv,x,hx,w,hp,he,hi,hs⟩ :=
    (h.control hf hw hJ).near_value h.gain hf.grid hf.order hk (sub_lt_self _ h.pos)
  obtain ⟨f,hf',hr,hd,hg⟩ :=
    (hw.links.lift h.edit.add h.edit.new.reg le_rfl).combine hf h.edit.new ha hb hu hab hv
      (hf.subset hx) hp (hf.subset he) hi
  have h₁ := hw.front
  have h₂ := hw.back
  rw [h.edit.time _ hf.initial _ hf.start hf.lo (.inl F.before)] at h₁
  rw [h.edit.time _ hf.finish _ hf.terminal hf.hi (.inr hf.after)] at h₂
  unfold Ends.tip at hr
  refine ⟨f,⟨hw.start,h₁,hf',by rwa [hr],by rw [hr]; exact hw.finish⟩,hd,?_⟩
  have h₃ := hw.budget
  unfold Ends.base at h₃
  rw [J.total_middle F.low F.top,hr]
  linarith

theorem Frame.Ready.low_top (hf : F.Ready S N) : F.low ≤ F.top :=
  F.before.trans (hf.order.trans hf.after)

theorem Success.lower (h : Success F S K H L y z) (hf : F.Ready S N)
    (hw : Witness F S y K J e) (hJ : J.Valid y) (hJ' : J.Valid z) :
    J.maximum y + F.V S z - 5*K ≤ J.maximum z := by
  obtain ⟨w,hp,_,hs⟩ := h.path hf hw hJ
  exact hs.trans (hJ'.bound _ _ (hp.admits h.edit.new hf.initial hf.start hf.finish hf.terminal
    hf.lo hf.low_top hf.hi))

theorem Success.near (h : Success F S K H L y z) (hf : F.Ready S N)
    (hw : Witness F S y K J e) (hJ : J.Valid y) (hJ' : J.Valid z) :
    ∃ w, Trace J z F.low F.top e.i e.p w e.q ∧ inside F.D (e.tip J) w ∧
      J.Near z (10*K) e.i (e.p++w++e.q) := by
  obtain ⟨w,hp,hi,hs⟩ := h.path hf hw hJ
  exact ⟨w,hp,hi,hp.admits h.edit.new hf.initial hf.start hf.finish hf.terminal
    hf.lo hf.low_top hf.hi,by linarith [h.upper hf hw hJ hJ',h.pos]⟩

theorem Success.crosses (h : Success F S K H L y z) (hf : F.Ready S N)
    (hw : Witness F S y K J e) (hJ : J.Valid y) (hJ' : J.Valid z)
    (hp : Trace J z F.u F.v i p w q) (hn : J.Near z (10*K) i (p++w++q)) :
    Crosses S z F.u F.v F.B (H-100*K) (endpoint (J.site i) p) w := by
  apply (h.estimate hf hw hJ hp).2
  linarith [(h.range hf hw hJ).1,h.lower hf hw hJ hJ',hn.2]

theorem Success.increase (h : Success F S K H L y z) (hf : F.Ready S N)
    (hw : Witness F S y K J e) (hJ : J.Valid y) (hJ' : J.Valid z) :
    J.maximum z ≤ J.maximum y + L + 4*K := by
  linarith [h.upper hf hw hJ hJ',(h.range hf hw hJ).2]

end Coarse

end Coordinates

end Response

end
end KPZ
