module

public import KPZ.ObservedPaths.Line

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

open BoxBounds (clocksAt)
open RealMotion (Sound)

variable {J : Prices} {d : ℝ}

theorem finiteDepth (h : Sound (clocksAt ξ)) (d : ℝ) (i : ℤ) :
    FiniteDepth (clocksAt ξ d) i := by
  obtain ⟨L,hL⟩ := h.depth d
  exact ⟨_,hL.bound i⟩

def Before (x : ℤ) (w : List Move) (ω : Slice) (p : List Move) :=
  (∃ q, w = p ++ q) ∧ Segment ω x p

theorem Before.unique (h : Before x w ω p) (g : Before x w ω q) : p = q := by
  obtain ⟨_,hp,hq⟩ := (Filter.Eventually.and h.2 g.2).exists
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨b,hb⟩ := g.1
  exact (matching_prefix hp hq (ha.symm.trans hb)).1

theorem before_exists (h : Sound (clocksAt ξ)) (hw : Segment (clocksAt ξ N) x w)
    (hd : d ≤ N) : ∃ p, Before x w (clocksAt ξ d) p := by
  obtain ⟨B,hi,hp⟩ := ((contains_eventually x w).and hw).exists
  obtain ⟨s,hs⟩ := h.prefix hd B
  rw [← hs] at hp
  obtain ⟨p,q,rfl,hp,_⟩ := hp.split
  exact ⟨p,⟨q,rfl⟩,hi.append.1.segment (h.consistent _) hp⟩

theorem Before.right (hp : Before x w (clocksAt ξ d) p) (h : Sound (clocksAt ξ)) :
    ∀ᶠ s in 𝓝[>] d, Before x w (clocksAt ξ s) p := by
  obtain ⟨B,hi,hw⟩ := ((contains_eventually x p).and hp.2).exists
  filter_upwards [h.right d B] with s hs
  exact ⟨hp.1,hi.segment (h.consistent _) (by rwa [hs])⟩

theorem Wins.left (hw : Wins J x w (clocksAt ξ N)) (h : Sound (clocksAt ξ))
    (hu : Optimum J y u (clocksAt ξ N)) (hd : d ≤ N)
    (hp : Before x w (clocksAt ξ d) p) (hq : Before y u (clocksAt ξ d) q) :
    endpoint x p ≤ endpoint y q := by
  obtain ⟨B,hw',hu',hp',hq'⟩ := (hw.and ((hu.boxes (h.consistent _) (finiteDepth h _)).and
    (Filter.Eventually.and hp.2 hq.2))).exists
  obtain ⟨s,hs⟩ := h.prefix hd B
  obtain ⟨a,ha⟩ := hp.1
  obtain ⟨b,hb⟩ := hq.1
  rw [← hs,ha] at hw'
  rw [← hs,hb] at hu'
  exact hw'.left hu' hp' hq'

theorem measurable_before (x : ℤ) (w p : List Move) :
    MeasurableSet {ω | Before x w ω p} := by
  simp only [Before,Set.ofPred_and]
  exact (MeasurableSet.const _).inter (Segment.measurable x p)

theorem measurable_clock (d : ℝ) : Measurable (fun ξ => clocksAt ξ d) :=
  ClockPath.measurable_history d

end
end KPZ.ObservedPaths
