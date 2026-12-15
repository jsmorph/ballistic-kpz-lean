module

public import KPZ.Offers.OneCut
public import KPZ.ClockPath.DynamicsLeft
public import KPZ.ClockPath.Right

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Coordinates Coordinates.Annulus Band
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {T : Set ℝ} {J : Prizes} {s : ℝ≥0} {H r b c l : ℝ} {i j k : ℤ} {ω : Input}
    {w f g : List Move}

def At (α : Slice) (i : ℤ) (w : List Move) (j : ℤ) :=
  ∃ p q, w = p++q ∧ Segment α i p ∧ endpoint i p = j

def Contender (J : Prizes) (ω α : Slice) (A : ℝ) (j : ℤ) :=
  ∃ i ∈ J.indices, ∃ w, Segment ω (J.site i) w ∧
    J.free ω ≤ score w + J.reward i + A ∧ At α (J.site i) w j

def Histories (ξ : Timeline) (d : ℝ) := ClockPath.history d ξ

def AtCut (ξ : Timeline) (d : ℝ) (α : Slice) :=
  α = Histories ξ d ∨ α = ClockPath.left (Histories ξ) d

def Simultaneous (J : Prizes) (N : ℝ≥0) (A W : ℝ) (ξ : Timeline) :=
  ∀ {d : ℝ}, d ∈ Icc (0:ℝ) N → ∀ {α θ : Slice}, AtCut ξ d α → AtCut ξ d θ →
    ∀ {x y : ℤ}, Contender J (Histories ξ N) α A x →
      Contender J (Histories ξ N) θ A y → |(x:ℝ)-y| ≤ W

def Between (α θ ρ : Slice) := ∀ B : Box, (α B).IsPrefix (θ B) ∧ (θ B).IsPrefix (ρ B)

variable {α θ ρ : Slice} {ξ : Timeline} {d : ℝ}

private theorem moves_prefix {r s : History} {p q : List Move}
    (h : r.IsPrefix s) (hp : Path r i p) (hq : Path s i q) (he : p++f = q++g) :
    p.IsPrefix q := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨u,t,rfl,hu,_⟩ := hq.split
  rw [List.append_assoc] at he
  exact ⟨t,by rw [(matching_prefix hp hu he).1]⟩

theorem At.visit (h : At θ i (f++w++g) j) (hs : Between α θ ρ)
    (ha : Segment α i f) (hb : Segment ρ i (f++w)) :
    visits (endpoint i f) w j := by
  obtain ⟨p,q,he,hp,rfl⟩ := h
  obtain ⟨B,h₁,h₂,h₃⟩ := (ha.and (hp.and hb)).exists
  obtain ⟨r,rfl⟩ := moves_prefix (hs B).1 h₁ h₂ ((List.append_assoc ..).symm.trans he)
  obtain ⟨v,hv⟩ := moves_prefix (hs B).2 h₂ h₃ he.symm
  rw [List.append_assoc] at hv
  exact ⟨r,v,List.append_cancel_left hv.symm,(endpoint_append ..).symm⟩

theorem AtCut.between (h : AtCut ξ d θ) (hξ : ClockPath.Regular (Histories ξ))
    (h₁ : b = 0 ∨ b < d) (h₂ : d ≤ c) :
    Between (Histories ξ b) θ (Histories ξ c) := by
  intro B
  rcases h with rfl | rfl
  · refine ⟨?_,hξ.prefix h₂ B⟩
    rcases h₁ with rfl | h₁
    · rw [hξ.zero _ le_rfl]; exact List.nil_prefix
    exact hξ.prefix h₁.le B
  refine ⟨?_,(ClockPath.left_prefix _ _ _).trans (hξ.prefix h₂ B)⟩
  rcases h₁ with rfl | h₁
  · rw [hξ.zero _ le_rfl]; exact List.nil_prefix
  obtain ⟨r,hr,hr'⟩ := ((ClockPath.left_limit hξ d B).and
    ((eventually_gt_nhds h₁).filter_mono nhdsWithin_le_nhds)).exists
  rw [← hr]
  exact hξ.prefix hr'.le B

theorem Contender.near (h : Contender J (read ω 0 N) θ A j) :
    ∃ i w, (objective J N).Near ω A i w ∧ At θ (J.site i) w j := by
  obtain ⟨i,hi,w,hw,hv,hz⟩ := h
  refine ⟨i,w,⟨⟨hi,hw,Set.mem_univ _⟩,?_⟩,hz⟩
  simp only [Coarse.Problem.total,objective,earned]
  linarith only [hv]

theorem position (h : Segment (Histories ξ N) i w) (hξ : ClockPath.Regular (Histories ξ))
    (hd : d ≤ N) (hθ : AtCut ξ d θ) : ∃ j, At θ i w j := by
  obtain ⟨B,hB,hp⟩ := ((Coarse.confined i w).and h).exists
  obtain ⟨r,hr⟩ := (hθ.between hξ (Or.inl rfl) hd B).2
  rw [← hr] at hp
  obtain ⟨p,q,rfl,hp,_⟩ := hp.split
  have hc : Consistent θ := hθ.elim (fun e => e.symm ▸ hξ.consistent d)
    (fun e => e.symm ▸ ClockPath.consistent_left hξ d)
  exact ⟨_,p,q,rfl,hB.append.1.segment hc hp,rfl⟩

theorem eligible_stop (h : Sampled T ω) (h₀ : 0 ∈ T) (ha : (a:ℝ) ∈ T) (hN : (N:ℝ) ∈ T)
    (ht : a ≤ N) (hw : (objective J N).Near ω A i w) (hx : Stop ω a (J.site i) w x) :
    Encounter.Eligible J a N A x (timeline ω) := by
  obtain ⟨p,q,rfl,hp,hq⟩ := h.split h₀ hN ha a.coe_nonneg (NNReal.coe_le_coe.mpr ht) hw.1.2.1
  rw [hx.unique ⟨p,q,rfl,hp,rfl⟩]
  obtain ⟨B,hB⟩ := hp.exists
  obtain ⟨l,hl,hl'⟩ := score_above ((Reversal.score_threshold (h.depth _ h₀ _ ha (J.site i))).mpr
    ⟨B,p,hB,rfl,le_rfl⟩)
  refine ⟨i,hw.1.1,l,hl,?_⟩
  obtain ⟨C,hC⟩ := hq.exists
  have hs : (score q:ℝ) ≤ flatLevel (endpoint (J.site i) p) (read ω a N) :=
    Nat.cast_le.mpr (hC.le_best.trans ((h.depth _ ha _ hN _).le_seed C))
  have hh := hw.2
  simp only [timeline,objective,Coarse.Problem.total,earned,score_append,Nat.cast_add] at hh ⊢
  linarith only [hh,hs,Nat.cast_le (α := ℝ) |>.mpr hl']

theorem Control.locate (h : Control T J s N H ω) (hb : b ∈ T) (hc : c ∈ T)
    (ha : (a:ℝ) ∈ T) (h₁ : 0 ≤ b) (h₂ : 2*(s:ℝ) ≤ c-b) (h₃ : c ≤ N)
    (hba : b ≤ a) (hac : (a:ℝ) ≤ c) (hA : A ≤ beta s)
    (hd : Between (read ω 0 b) θ (read ω 0 c))
    (hx : Contender J (read ω 0 N) θ A x) :
    ∃ k, Encounter.Eligible J a N A k (timeline ω) ∧
      |(x:ℝ)-k| ≤ 4*H*spatialWidth (duration b c) := by
  obtain ⟨i,w,hw,hx⟩ := hx.near
  obtain ⟨k,hk⟩ := h.stop h.zero ha h.finish a.coe_nonneg (hac.trans h₃) hw.1.2.1
  refine ⟨k,eligible_stop h.toSampled h.zero ha h.finish
    (NNReal.coe_le_coe.mp (hac.trans h₃)) hw hk,?_⟩
  obtain ⟨f,w,g,rfl,he⟩ := Coarse.trace_of_admits hw.1 h.toSound h.zero hb hc h.finish
    h₁ (hba.trans hac) h₃
  have h₄ := hx.visit hd he.front (h.concat h.zero hb hc h₁ (hba.trans hac) he.front he.middle)
  have h₅ := h.visits_at h.zero hb ha hc h₁ hba hac he.front he.middle hk
  have h₆ := h.range hb hc h₁ h₂ h₃ hA hw he h₄
  have h₇ := h.range hb hc h₁ h₂ h₃ hA hw he h₅
  rw [abs_le] at h₆ h₇ ⊢
  constructor <;> linarith only [h₆,h₇]

end
end KPZ.Offers
