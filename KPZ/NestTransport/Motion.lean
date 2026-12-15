module

public import KPZ.NestTransport.Window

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

namespace Scope

variable (h : Scope μ D K τ ξ N r c T x)
include h

theorem motion (hs : Window r c T a b) (ht : a ≤ c.2)
    (hε : 0 < ε) (hu : ε ≤ 1) (hτ : τ ≤ ε) (hm : c.2-μ.δ (allowance μ D) ε*r ≤ a)
    (hn : Near J N c (recenter c x) (ξ*beta r) i v)
    (hr : Restricted (recenter c x) c N r D (source J c i) v)
    (hf : Coarse.Part (recenter c x) (-c.2) (a-c.2) (b-c.2) (N-c.2) (source J c i) v j f)
    (ho : Position (recenter c x) (-c.2) (source J c i) v 0 k) :
    |(k:ℝ)-j| ≤ 8*ε*spatialWidth r := by
  have hs' : Window r c T a c.2 :=
    ⟨hs.left,h.center,hs.low,ht,by linarith only [r.coe_nonneg]⟩
  obtain ⟨l,g,hg⟩ := h.portion hs' hn
  rw [sub_self] at hg
  have h₁ := offset_mem c hs.left
  have h₂ := offset_zero c T
  have h₃ := sub_nonpos.mpr ht
  have h₄ : 0 ≤ 8*(r:ℝ) := by positivity
  have hj := position_unique (left_position hf) (left_position hg)
  have hk := position_unique ho (right_position hg h.clear.full.toSound
    (horizons_start _ _ _) (horizons_subset _ _ _ h₁) (horizons_subset _ _ _ h₂)
    (h.before.trans hs.low) h₃)
  obtain ⟨hB,hL⟩ := h.piece hn hr h₁ h₂ hs.low h₃ h₄ hg
  have hK := h.one.trans (allowance_ge μ h.one)
  have hδ := μ.positive hK hε hu
  rw [hj,hk]
  refine (h.clear.bound.bounded.motion hK h.limit hτ hu (h.span h₁ h₂ hs.low h₃ h₄)
    ?_ hg.middle (Or.inl ((expand h.pos h.one hB.start).mono
      (show 0 < 8*r by have := h.pos; positivity) (allowance_ge μ h.one))) hL).trans ?_
  · push_cast
    linarith only [hm,mul_nonneg hδ.le r.coe_nonneg]
  linarith only [mul_le_mul_of_nonneg_left (size h.pos).1 hε.le]

end Scope
end Discovery

end
end Nest

end Coordinates

end Response

end KPZ
