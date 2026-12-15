module

public import KPZ.Response.HorizonFrame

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

open Coarse

variable {d : ComparisonData} {S : Set ℝ} {y : Input} {D l : ℕ}
    {c : Center} {N : ℝ≥0} {a b u v : ℝ} {x i : ℤ} {w p : List Move}

theorem Horizon.extend_left (h : Horizon d S y D l c N) (ha : Interior S c N a b)
    (hp : Part y (-c.2) a b (N-c.2) x w i p) (hu : u ∈ S) (hs : -c.2 ≤ u) (ht : u ≤ a) :
    ∃ j f, Part y (-c.2) u b (N-c.2) x w j (f++p) ∧
      Segment (read y u a) j f ∧ endpoint j f = i := by
  obtain ⟨s,t,rfl,hs',rfl,hp,ht'⟩ := hp
  obtain ⟨g,f,rfl,hg,hf⟩ := h.sampled.split (horizons_start S c N)
    (horizons_subset S c N ha.left) (horizons_subset S c N hu) hs ht hs'
  rw [endpoint_append] at hp ht' ⊢
  have h₁ := h.concat hu ha.left ha.right ht ha.time hf hp
  exact ⟨_,f,⟨g,t,by simp only [List.append_assoc],hg,rfl,h₁,
    by rwa [endpoint_append]⟩,hf,rfl⟩

theorem Horizon.extend_right (h : Horizon d S y D l c N) (ha : Interior S c N a b)
    (hp : Part y (-c.2) a b (N-c.2) x w i p) (hv : v ∈ S) (ht : b ≤ v) (hs : v ≤ N-c.2) :
    ∃ f, Part y (-c.2) a v (N-c.2) x w i (p++f) ∧
      Segment (read y b v) (endpoint i p) f := by
  obtain ⟨s,t,rfl,hs',rfl,hp,ht'⟩ := hp
  obtain ⟨f,g,rfl,hf,hg⟩ := h.sampled.split (horizons_subset S c N ha.right)
    (horizons_stop S c N) (horizons_subset S c N hv) ht hs ht'
  have h₁ := h.concat ha.left ha.right hv ha.time ht hp hf
  exact ⟨f,⟨s,g,by simp only [List.append_assoc],hs',rfl,h₁,
    by rwa [endpoint_append]⟩,hf⟩

theorem Horizon.extend (h : Horizon d S y D l c N) (ha : Interior S c N a b)
    (hp : Part y (-c.2) a b (N-c.2) x w i p)
    (hh : Interior S c N u v) (hu : u ≤ a) (hv : b ≤ v) :
    ∃ j f g, Part y (-c.2) u v (N-c.2) x w j (f++p++g) ∧
      Segment (read y u a) j f ∧ endpoint j f = i ∧ Segment (read y b v) (endpoint i p) g := by
  obtain ⟨j,f,h₁,h₂,rfl⟩ := h.extend_left ha hp hh.left hh.start hu
  obtain ⟨g,h₃,h₄⟩ := h.extend_right
    ⟨hh.left,ha.right,hh.start,hu.trans ha.time,ha.stop⟩ h₁ hh.right hv hh.stop
  rw [endpoint_append] at h₄
  exact ⟨j,f,g,h₃,h₂,rfl,h₄⟩

theorem part_boxed {r : ℝ≥0} {M : ℝ} (hp : Part y u a b v x w i p) (hm : Boxed r M x w) :
    Boxed r M i p := by
  obtain ⟨s,t,rfl,_,rfl,_⟩ := hp
  exact (pieces (pieces hm).1).2

theorem whole_anchor (hw : Candidate S y l c N x w) :
    ∃ z, visits x w z ∧ NearZero (dyad l) 1 z := by
  obtain ⟨_,_,_,z,⟨p,q,rfl,_,rfl⟩,hz⟩ := hw.visits
  exact ⟨_,⟨p,q,rfl,rfl⟩,hz⟩

end Shell

end Coordinates

end Response

end
end KPZ
