module

public import KPZ.ObservedPaths.Grid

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
variable {G F : Finset (Cut N)} {L : (G → ℤ) → ℕ → Prop}
  {H : Set (F → Mark)}

namespace Grid

variable {g : Grid N F G}

def marks (g : Grid N F G) (x : ℤ) (W : Itinerary g.n) (i : F) : Mark :=
  (x,key (initial W (g.f i)))

def accepts (g : Grid N F G) (H : Set (F → Mark)) (x : ℤ) (W : Itinerary g.n) :=
  g.marks x W ∈ H

def asks (g : Grid N F G) (L : (G → ℤ) → ℕ → Prop) (z : Fin (g.n+1) → ℤ) :=
  L (fun i => z (g.g i))

theorem Exact.ordinary (h : g.Exact ξ) (hp : Possible B (g.asks L) (pieces g.v B ξ)) :
    Ordinary G L ξ := by
  obtain ⟨x,W,hW,hi,hl⟩ := hp
  refine ⟨x,joined W,hi.segment (h.consistent _) (by rw [← h.whole]; exact hW.path),
    fun i => initial W (g.g i),?_,hl⟩
  intro i
  simpa only [g.tested] using h.before hW hi (g.g i)

theorem Exact.selected (h : g.Exact ξ) (hw : Wins J x w (clocksAt ξ N)) :
    ∀ᶠ B in atTop, ∃ W, Chosen J x W (pieces g.v B ξ) ∧ joined W = w ∧
      g.marks x W = (fun i : F => record J N ξ i.val) := by
  filter_upwards [hw,contains_eventually x w] with B hp hi
  rw [← h.whole] at hp
  obtain ⟨W,hW,rfl⟩ := path_follows hp.2.1
  refine ⟨W,⟨hW,hp⟩,rfl,?_⟩
  funext i
  exact (record_eq hw (by simpa only [g.observed] using h.before hW hi (g.f i))).symm

theorem Exact.tested (h : g.Exact ξ) (hu : Route G L ξ y u) :
    ∀ᶠ B in atTop, ∃ U, Follows y U (pieces g.v B ξ) ∧ joined U = u ∧
      Request B (g.asks L) y U := by
  obtain ⟨hu,f,hf,hl⟩ := hu
  filter_upwards [hu,contains_eventually y u] with B hp hi
  rw [← h.whole] at hp
  obtain ⟨U,hU,rfl⟩ := path_follows hp
  refine ⟨U,hU,rfl,hi,?_⟩
  have he : (fun i => positions y U (g.g i)) = (fun i => endpoint y (f i)) := by
    funext i
    have hb := h.before hU hi (g.g i)
    rw [g.tested] at hb
    exact congrArg _ (hb.unique (hf i))
  rwa [asks,he]

theorem Exact.known (h : g.Exact ξ) (J : Prices) (H : Set (F → Mark)) :
    ∀ᶠ B in atTop, Known J (g.accepts H) (pieces g.v B ξ) →
      (fun i : F => record J N ξ i.val) ∈ H := by
  obtain ⟨x,w,hw⟩ := wins_exists (h.consistent _) (finiteDepth h.toSound N) J
  filter_upwards [h.selected hw] with B hB hk
  obtain ⟨W,hc,_,he⟩ := hB
  obtain ⟨y,U,hu,ha⟩ := hk
  obtain ⟨rfl,rfl⟩ := hc.unique hu
  rw [← he]
  exact ha

theorem Exact.joint (h : g.Exact ξ) (hw : Avoiding J G L ξ)
    (hk : (fun i : F => record J N ξ i.val) ∈ H) :
    ∀ᶠ B in atTop, Joint J B (g.accepts H) (g.asks L) (pieces g.v B ξ) := by
  obtain ⟨x,w,y,u,hw,hu,ha⟩ := hw
  filter_upwards [h.selected hw,h.tested hu,ha] with B hc hr he
  obtain ⟨W,hW,rfl,hm⟩ := hc
  obtain ⟨U,hU,rfl,hp⟩ := hr
  exact ⟨x,W,hW,by rwa [accepts,hm],y,U,hU,hp,by rwa [h.whole]⟩

end Grid

end
end KPZ.ObservedPaths
