module

public import KPZ.Response.NestConnection
public import KPZ.NestTransport.Portions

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

open Geometry Calibration

variable {μ : Modulus} {d : Bounds μ} {c : Center} {z : Tile} {N r : ℝ≥0} {T : Set ℝ}
    {x y : Input} {a b : ℝ} {Q K τ : ℝ} {i j : ℤ} {w : List Move}
variable {J : Prizes} {L : ℝ} {v : List Move}

theorem Nearby.outside (h : Nearby d.Q c z N r T) :
    -8*((8*r:ℝ≥0):ℝ) ∈ relative c T ∧ 8*((8*r:ℝ≥0):ℝ) ∈ relative c T := by
  obtain ⟨k,hk⟩ := h.integer
  constructor
  · exact Band.subset_cuts _ (.inl ⟨-8*(8*(k:ℚ)),by norm_num [hk]⟩)
  exact Band.subset_cuts _ (.inl ⟨8*(8*(k:ℚ)),by norm_num [hk]⟩)

theorem Clear.track (h : Clear μ d.K τ c N r T x) (hz : Nearby d.Q c z N r T)
    (hm : Geometry.Maximal J N c (recenter c x) L) (hL : L ≤ beta r)
    (hw : Geometry.Near J N c (recenter c x) L i w)
    (hv : Visits (relative c T) (recenter c x) c (8*r) (source J c i) w)
    (hp : Part x 0 (frame d.Q r z).low (frame d.Q r z).top N (J.site i) w j v) :
    NearZero (8*r) (coreRadius μ) (j-c.1) ∧
    NearZero (8*r) (coreRadius μ) (endpoint j v-c.1) ∧
    |Band.earned (frame d.Q r z).low (frame d.Q r z).top v| ≤
      μ.C 1*beta (8*r) := by
  let F := frame d.Q r z
  have hl : 8*((8*r:ℝ≥0):ℝ) ≤ c.2 := by norm_num; linarith only [hz.before]
  have ht : 8*((8*r:ℝ≥0):ℝ) ≤ N-c.2 := by norm_num; linarith only [hz.after]
  have ha : -8*((8*r:ℝ≥0):ℝ) ≤ F.low-c.2 := by
    unfold F
    rw [frame_low]
    norm_num
    linarith only [(abs_le.mp hz.time).1,r.coe_nonneg]
  have hb : F.top-c.2 ≤ 8*((8*r:ℝ≥0):ℝ) := by
    unfold F
    rw [frame_top]
    norm_num
    linarith only [(abs_le.mp hz.time).2,r.coe_nonneg]
  have hg := h.bound.from_maximal hl ht h.full hm
  have h₁ : Geometry.Near J N c (recenter c x) (beta (8*r)) i w :=
    ⟨hw.1,hw.2.1,hw.2.2.trans (add_le_add le_rfl (hL.trans (beta_mono hz.pos (up_mono r))))⟩
  obtain ⟨m,f,hf,he⟩ := hg.range h₁ hv
  have hu := (h.part hz.ready.initial hz.ready.start hz.ready.finish hz.ready.terminal).mp hp
  rw [zero_sub] at hu
  have h₂ : -c.2 ∈ relative c T := by simpa using offset_mem c hz.ready.initial
  have h₃ := offset_mem c hz.ready.terminal
  have h₄ := offset_mem c hz.ready.start
  have h₅ := offset_mem c hz.ready.finish
  have h₆ := sub_le_sub_right hz.ready.low_top c.2
  have h₇ := KPZ.Matching.part_sub h.centered.toSound h₂ h₃
    hz.outside.1 hz.outside.2 h₄ h₅ (by linarith only [hl]) ha h₆ hb ht hf hu
  have h₈ := KPZ.Matching.boxed_part h₇ he
  have h₉ := hg.cost h₁ hv h₄ h₅ ha h₆ hb hu
  rw [Band.earned,sub_sub_sub_cancel_right] at h₉
  have h₁₀ := h₈.mono (hz.pos.trans_le (up_mono r))
    (show μ.C 1 ≤ coreRadius μ by unfold coreRadius; linarith)
  exact ⟨h₁₀.start,by simpa only [sub_eq_add_neg,endpoint_shift] using h₁₀.finish,h₉⟩

theorem Clear.ends (h : Clear μ d.K τ c N r T x) (hz : Nearby d.Q c z N r T)
    (hm : Geometry.Maximal J N c (recenter c x) L) (hL : L ≤ beta r)
    (hw : Geometry.Near J N c (recenter c x) L i w)
    (hv : Visits (relative c T) (recenter c x) c (8*r) (source J c i) w) :
    ∃ e, EndsNear d c z N r x (Annulus.objective J N) e ∧
      e.i = i ∧ ∃ q, w = e.p++q := by
  let F := frame d.Q r z
  let P := Annulus.objective J N
  have hn : P.Near x L i w :=
    (h.near hz.ready.initial hz.center hz.ready.terminal hz.start hz.stop).mpr hw
  obtain ⟨p,f,q,rfl,hp⟩ := trace_of_admits hn.1 h.absolute.toSound hz.ready.initial
    hz.ready.start hz.ready.finish hz.ready.terminal hz.ready.lo hz.ready.low_top hz.ready.hi
  let e : Ends := ⟨i,p,endpoint (endpoint (P.site i) p) f,q⟩
  have h₀ : Part x 0 F.low F.top N (J.site i) (p++f++q) (endpoint (P.site i) p) f :=
    ⟨p,q,rfl,hp.front,rfl,hp.middle,hp.back⟩
  obtain ⟨h₁,h₂,h₃⟩ := h.track hz hm hL hw hv h₀
  refine ⟨e,⟨hp.start,hp.front,hp.back,hp.finish,?_,h₁,h₂⟩,rfl,f++q,List.append_assoc ..⟩
  have hv' : P.Valid x := h.absolute.valid hz.ready.initial hz.ready.terminal N.coe_nonneg J
  have h₄ := hv'.bound _ _ hn.1
  have h₅ := hn.2
  rw [P.total_middle F.low F.top] at h₄ h₅
  change |P.maximum x - (P.front F.low i p + P.back F.top _ q)| ≤ _
  have h₆ : 8*μ.C 1*beta r + beta r ≤ d.H*beta r := by
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right d.witness (beta_pos r).le
  have h₇ := mul_le_mul_of_nonneg_left (up_eight hz.pos).2
    (show 0 ≤ μ.C 1 by linarith only [μ.large le_rfl])
  change |Band.earned F.low F.top f| ≤ _ at h₃
  exact abs_le.mpr ⟨by linarith only [h₄,(abs_le.mp h₃).1,h₆,h₇,beta_pos r],
    by linarith only [h₅,(abs_le.mp h₃).2,hL,h₆,h₇]⟩

end Nest

end Coordinates

end Response

end
end KPZ
