module

public import KPZ.Response.ShellLocal
public import KPZ.Response.GeometryOriginal

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

structure Horizon (d : ComparisonData) (S : Set ℝ) (y : Input) (D l : ℕ) (c : Center) (N : ℝ≥0)
    : Prop extends Tested d S y D l where
  sampled : Sampled (horizons S c N) y
  before : 8*(dyad l:ℝ) ≤ c.2
  after : 8*(dyad l:ℝ) ≤ N-c.2

structure Candidate (S : Set ℝ) (y : Input) (l : ℕ) (c : Center) (N : ℝ≥0)
    (x : ℤ) (w : List Move) : Prop where
  path : Segment (read y (-c.2) (N-c.2)) x w
  visits : Visits S y c (dyad l) x w
  upper : ∀ ⦃v⦄, Segment (read y (-c.2) (N-c.2)) x v →
    earned (-c.2) (N-c.2) v ≤ earned (-c.2) (N-c.2) w + beta (dyad l)

structure Interior (S : Set ℝ) (c : Center) (N : ℝ≥0) (a b : ℝ) : Prop where
  left : a ∈ S
  right : b ∈ S
  start : -c.2 ≤ a
  time : a ≤ b
  stop : b ≤ N-c.2

structure Around (S : Set ℝ) (c : Center) (N : ℝ≥0) (l : ℕ) (a b : ℝ) : Prop
    extends Interior S c N a b where
  before : a ≤ -8*(dyad l:ℝ)
  after : 8*(dyad l:ℝ) ≤ b

def Competes (y : Input) (a b : ℝ) (i : ℤ) (w : List Move) (L : ℝ) :=
  ∀ ⦃v⦄, Segment (read y a b) i v → endpoint i v = endpoint i w →
    earned a b v ≤ earned a b w + L

open Coarse

variable {d : ComparisonData} {S : Set ℝ} {y : Input} {D l : ℕ}
    {c : Center} {N : ℝ≥0} {a b L : ℝ} {x i : ℤ} {w p : List Move} {J : Prizes}

theorem candidate (h : Maximal J N c y L) (hw : Near J N c y (beta (dyad l)) i w)
    (hv : Visits S y c (dyad l) (source J c i) w) :
    Candidate S y l c N (source J c i) w := by
  refine ⟨hw.2.1,hv,?_⟩
  intro v hv
  have h₁ := h.upper hw.1 hv
  have h₂ := hw.2.2
  unfold Geometry.total at h₁ h₂
  linarith only [h₁,h₂]

theorem Horizon.part (h : Horizon d S y D l c N) (hw : Candidate S y l c N x w)
    (ha : Interior S c N a b) :
    ∃ i p, Part y (-c.2) a b (N-c.2) x w i p := by
  have h₁ := horizons_start S c N
  have h₂ := horizons_stop S c N
  have h₃ := horizons_subset S c N ha.left
  have h₄ := horizons_subset S c N ha.right
  obtain ⟨u,t,rfl,hu,ht⟩ := h.sampled.split h₁ h₂ h₄ (ha.start.trans ha.time) ha.stop hw.path
  obtain ⟨s,p,rfl,hs,hp⟩ := h.sampled.split h₁ h₄ h₃ ha.start ha.time hu
  rw [endpoint_append] at ht
  exact ⟨_,p,s,t,rfl,hs,rfl,hp,ht⟩

theorem Horizon.competes (h : Horizon d S y D l c N) (hw : Candidate S y l c N x w)
    (ha : Interior S c N a b) (hp : Part y (-c.2) a b (N-c.2) x w i p) :
    Competes y a b i p (beta (dyad l)) := by
  obtain ⟨s,t,rfl,hs,rfl,_,ht⟩ := hp
  intro v hv he
  have h₁ := horizons_start S c N
  have h₂ := horizons_stop S c N
  have h₃ := horizons_subset S c N ha.left
  have h₄ := horizons_subset S c N ha.right
  have h₅ := h.sampled.concat h₁ h₃ h₄ ha.start ha.time hs hv
  have h₆ := h.sampled.concat h₁ h₄ h₂ (ha.start.trans ha.time) ha.stop h₅
    (show Segment (read y b (N-c.2)) (endpoint x (s++v)) t by rwa [endpoint_append,he])
  have h₇ := hw.upper h₆
  simp only [earned_append (-c.2) b (N-c.2),earned_append (-c.2) a b] at h₇
  linarith only [h₇]

theorem Horizon.anchor (h : Horizon d S y D l c N) (hw : Candidate S y l c N x w)
    (ha : Around S c N l a b) (hp : Part y (-c.2) a b (N-c.2) x w i p) :
    ∃ z, visits i p z ∧ NearZero (dyad l) 1 z := by
  obtain ⟨s,t,rfl,hs,rfl,hp,_⟩ := hp
  obtain ⟨u,hu,h₁,z,⟨f,g,h₂,hf,rfl⟩,hz⟩ := hw.visits
  have h₃ : a ≤ u := by linarith only [ha.before,(abs_le.mp h₁).1,(dyad l).coe_nonneg]
  have h₄ : u ≤ b := by linarith only [ha.after,(abs_le.mp h₁).2,(dyad l).coe_nonneg]
  obtain ⟨m,n,rfl,hm,_⟩ := h.split ha.left ha.right hu h₃ h₄ hp
  have h₅ := h.sampled.concat (horizons_start S c N) (horizons_subset S c N ha.left)
    (horizons_subset S c N hu) ha.start h₃ hs hm
  obtain ⟨_,hg,hf⟩ := (h₅.and hf).exists
  have h₆ : s++m = f := (Exposure.matching_prefix hg hf
    (show s++m++(n++t) = f++g by simpa only [List.append_assoc] using h₂)).1
  rw [← h₆,endpoint_append] at hz
  exact ⟨_,⟨m,n,rfl,rfl⟩,hz⟩

end Shell

end Coordinates

end Response

end
end KPZ
