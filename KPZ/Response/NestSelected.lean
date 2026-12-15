module

public import KPZ.Response.NestScreens

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Shell

variable {μ : Geometry.Modulus} {d : Bounds μ} {D ξ γ τ L ρ : ℝ} {u : Option ℝ}
    {M ε : ℝ≥0∞} {r R n N : ℝ≥0} {e : Experiment} {c : Center} {z : Tile}
    {T S : Set ℝ} {x : Input} {l : ℕ}

def Screen.wins (h : Screen d D ξ γ τ u M ε r N e) (c : Center) (T : Set ℝ) :=
  {x | Usable μ d.K τ c N r T (box d.Q r (h.grid.pick c)) x}

structure Selected (h : Screen d D ξ γ τ u M ε r N e) (c : Center)
    (T : Set ℝ) (x : Input) : Prop where
  chosen : h.grid.pick c ∈ h.grid.centers
  near : Nearby d.Q c (h.grid.pick c) N r T
  cuts : h.grid.S ⊆ T
  wins : x ∈ h.wins c T
  paired : Paired d c (h.grid.pick c) N r x e

theorem extend_frame {F : Frame} (h : F.Ready S N) (hs : S ⊆ T) : F.Ready T N :=
  ⟨h.large,h.fits,h.lo,h.hi,h.order,h.width,hs h.initial,hs h.terminal,hs h.start,
    hs h.finish,hs h.first,hs h.last,h.grid.trans hs⟩

theorem Screen.selected (h : Screen d D ξ γ τ u M ε (dyad l) N e)
    (hs : h.grid.S ⊆ T) (ht : c.2 ∈ T) (ht' : ∀ k : ℤ, (k:ℝ) ∈ T)
    (h₁ : 64*(dyad l:ℝ) ≤ c.2) (h₂ : 64*(dyad l:ℝ) ≤ N-c.2)
    (hw : 1 ≤ spatialWidth (dyad l)) (hL : L ≤ beta (dyad l))
    (hn : n ≤ N) (he : Evidence e n N ρ L (c,recenter c x)) (hx : x ∈ h.wins c T) :
    Selected h c T x := by
  have hz := Truncation.mem_sites.mpr ((Truncation.mem_sites.mp he.site).trans
    (pow_le_pow_left₀ n.coe_nonneg (NNReal.coe_le_coe.mpr hn) 4))
  obtain ⟨hm,ha,hb⟩ := h.grid.chosen c h₁ h₂ hz
  have hi : ∃ i : ℤ, (dyad l:ℝ) = i := ⟨2^l,by simp [dyad_real]⟩
  have hh : Nearby d.Q c (h.grid.pick c) N (dyad l) T :=
    ⟨dyad_pos _,hi,hw,h₁,h₂,ht,ht',ha,hb,extend_frame (h.grid.ready _ hm) hs⟩
  exact ⟨hm,hh,hs,hx,hx.old.paired hh he hL⟩

variable {A : Screen d D ξ γ τ u M ε R N e} {B : Screen d D ξ γ τ u M ε r N e}

theorem Selected.first (h : Selected A c T x) : root A.layer (A.grid.pick c) x :=
  ⟨h.chosen,probe_likely A.grid h.chosen h.near h.cuts h.wins h.paired
    MeasurableSet.univ (fun _ _ => trivial)⟩

theorem Selected.nested (ha : Selected A c T x) (hb : Selected B c T x)
    (hs : ∀ s ∈ S, s+c.2 ∈ T) (hq : ∀ q : ℚ, (q:ℝ) ∈ S)
    (hf : (c,recenter c x) ∈ faults S e N R D ξ u)
    (hg : γ ≤ 1/1000) (ht : 8*(r:ℝ) ≤ γ*R)
    (hw : 4*spatialWidth r ≤ spatialWidth R) (hk : 20*(d.H*beta r) ≤ ξ*beta R) :
    child A.layer (A.grid.pick c) B.layer (B.grid.pick c) x := by
  refine ⟨box_subset d.width hg ht hw ha.near.width ha.near.time ha.near.space
    hb.near.time hb.near.space,?_⟩
  obtain ⟨_,_,hd⟩ := A.detection ha.chosen ha.near hs hq ha.wins.old hf
  apply probe_likely B.grid hb.chosen hb.near hb.cuts hb.wins hb.paired
    (A.small _ ha.chosen).measurable
  intro y hy
  refine hd.retained ?_ ?_ hk hy
  · unfold left
    linarith only [ht,(abs_le.mp hb.near.time).1,r.coe_nonneg]
  unfold right
  linarith only [ht,(abs_le.mp hb.near.time).2,r.coe_nonneg]

end Nest

end Coordinates

end Response

end
end KPZ
