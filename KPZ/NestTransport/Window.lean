module

public import KPZ.NestTransport.Bounds

@[expose] public section

namespace KPZ

namespace Response

open Intervals

namespace Coordinates

namespace Nest

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Geometry Shell

variable {c : Center} {N r : ℝ≥0} {T S : Set ℝ} {x : Input} {a b : ℝ}
  {i j : ℤ} {v w : List Move} {J : Prizes} {L D K τ ξ : ℝ} {μ : Modulus}
open Band (earned earned_append)
namespace Discovery

variable {k : ℤ} {p f : List Move} {ε : ℝ}
variable {z : Tile} {e : Experiment} {F : Set Input} {γ : ℝ} {u : Option ℝ}

structure Window (r : ℝ≥0) (c : Center) (T : Set ℝ) (a b : ℝ) : Prop where
  left : a ∈ T
  right : b ∈ T
  low : -8*(r:ℝ) ≤ a-c.2
  order : a ≤ b
  high : b-c.2 ≤ 8*(r:ℝ)

namespace Scope

variable (h : Scope μ D K τ ξ N r c T x)
include h

theorem portion (hs : Window r c T a b)
    (hn : Near J N c (recenter c x) (ξ*beta r) i v) :
    ∃ j f, Coarse.Part (recenter c x) (-c.2) (a-c.2) (b-c.2) (N-c.2) (source J c i) v j f :=
  Matching.part_split h.clear.full.toSound (horizons_start _ _ _) (horizons_stop _ _ _)
    (horizons_subset _ _ _ (offset_mem c hs.left)) (horizons_subset _ _ _ (offset_mem c hs.right))
    (h.before.trans hs.low) (sub_le_sub hs.order le_rfl) (hs.high.trans h.after) hn.2.1

theorem contender (hs : Window r c T a b) (hz : |(z.2:ℝ)-c.1| ≤ spatialWidth r)
    (hn : Near J N c (recenter c x) (ξ*beta r) i v)
    (hr : Restricted (recenter c x) c N r D (source J c i) v)
    (hf : Coarse.Part (recenter c x) (-c.2) (a-c.2) (b-c.2) (N-c.2) (source J c i) v j f) :
    Coarse.Part x 0 a b N (J.site i) v (j+c.1) f ∧
    inside (testBand (D+1) r z) (j+c.1) f ∧
    -(8*allowance μ D*beta r) ≤ earned a b f := by
  obtain ⟨h₁,h₂⟩ := h.piece hn hr (offset_mem c hs.left) (offset_mem c hs.right)
    hs.low (by gcongr; exact hs.order) hs.high hf
  refine ⟨?_,physical hz h₁,?_⟩
  · apply (h.clear.part h.initial hs.left hs.right h.terminal).mpr
    simpa only [zero_sub,add_sub_cancel_right,source] using hf
  have h₃ := mul_le_mul_of_nonneg_left (size h.pos).2
    ((zero_le_one.trans h.one).trans (allowance_ge μ h.one))
  rw [earned,sub_sub_sub_cancel_right] at h₂
  unfold earned
  linarith only [h₂,h₃]

theorem found {j' k' : ℤ} {g : List Move}
    (hs : Window r c T a b) (hz : |(z.2:ℝ)-c.1| ≤ spatialWidth r)
    (hd : Detects (D+1) (8*allowance μ D) ξ γ r N e z F c.2 a b u)
    (hJ : J = e.A ∨ J = e.B)
    (hi : Near J N c (recenter c x) (ξ*beta r) i v)
    (hj : Near J N c (recenter c x) (ξ*beta r) j w)
    (hv : Restricted (recenter c x) c N r D (source J c i) v)
    (hw : Restricted (recenter c x) c N r D (source J c j) w)
    (hf : Coarse.Part (recenter c x) (-c.2) (a-c.2) (b-c.2) (N-c.2) (source J c i) v j' f)
    (hg : Coarse.Part (recenter c x) (-c.2) (a-c.2) (b-c.2) (N-c.2) (source J c j) w k' g)
    (hu : match u with
      | none => Coarse.Apart (read (recenter c x) (a-c.2) (b-c.2)) j' f k' g
      | some W => W < |(j':ℝ)-k'|) :
    Discovered T (D+1) (8*allowance μ D) ξ γ r N e z F c x := by
  obtain ⟨hf',h₁,h₂⟩ := h.contender hs hz hi hv hf
  obtain ⟨hg',h₃,h₄⟩ := h.contender hs hz hj hw hg
  refine ⟨a,hs.left,b,hs.right,by linarith only [hs.low,h.before],
    by linarith only [hs.high,h.after],u,hd,J,hJ,i,v,j,w,j'+c.1,f,k'+c.1,g,
    h.near.mpr hi,h.near.mpr hj,hf',hg',h₁,h₃,h₂,h₄,?_⟩
  cases u with
  | none =>
    apply (h.clear.apart hs.left hs.right).mpr
    simp only [add_sub_cancel_right]
    exact hu
  | some W =>
    simpa only [Int.cast_add,add_sub_add_right_eq_sub] using hu

end Scope
end Discovery

end
end Nest

end Coordinates

end Response

end KPZ
