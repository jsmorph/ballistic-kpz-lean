module

public import KPZ.NestTransport.Separated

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

theorem diameter {d : ℝ} (hε : 0 < ε) (hu : ε ≤ 1) (hτ : τ ≤ ε) (hδ : ε ≤ d/640)
    (hiT : ∀ k : ℤ, (k:ℝ) ∈ T) (ht : |(z.1:ℝ)-c.2| ≤ (r:ℝ)/8)
    (hz : |(z.2:ℝ)-c.1| ≤ spatialWidth r)
    (hd : DetectsAt (D+1) (8*allowance μ D) ξ γ (μ.δ (allowance μ D) ε) r N e z F (some d))
    (hJ : J = e.A ∨ J = e.B) (hf : Failed S N r D ξ (some d) J (c,recenter c x)) :
    Discovered T (D+1) (8*allowance μ D) ξ γ r N e z F c x := by
  obtain ⟨i,v,j,w,hi,hj,hv,hw,o,p,ho,hp,hn⟩ := hf
  obtain ⟨a,b,ha,hb,hdet⟩ := (hd _ ht).2 d rfl
  have hs := μ.small (h.one.trans (allowance_ge μ h.one)) hε hu
  have hwin : Window r c T a b := ⟨hdet.1.elim fun n he => he.symm ▸ hiT n,
    hdet.2.1.elim fun n he => he.symm ▸ hiT n,
    by linarith only [ha,mul_le_mul_of_nonneg_right hs r.coe_nonneg,r.coe_nonneg],
    hdet.2.2.1,by linarith only [hb,r.coe_nonneg]⟩
  obtain ⟨i',f,hf⟩ := h.portion hwin hi
  obtain ⟨j',g,hg⟩ := h.portion hwin hj
  refine h.found hwin hz hdet hJ hi hj hv hw hf hg ?_
  have h₁ := h.motion hwin (hwin.order.trans hb) hε hu hτ ha hi hv hf ho
  have h₂ := h.motion hwin (hwin.order.trans hb) hε hu hτ ha hj hw hg hp
  rw [abs_sub_comm] at h₂
  change d/20*spatialWidth r < |(i':ℝ)-j'|
  linarith only [hn,h₁,h₂,abs_sub_le (o:ℝ) i' p,abs_sub_le (i':ℝ) j' p,
    mul_le_mul_of_nonneg_right hδ (spatialWidth_pos h.pos).le,
    mul_pos hε (spatialWidth_pos h.pos)]

end Scope
end Discovery

end
end Nest

end Coordinates

end Response

end KPZ
