module

public import KPZ.NestTransport.Scope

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

namespace Scope

variable (h : Scope μ D K τ ξ N r c T x)
include h

theorem whole (hn : Near J N c (recenter c x) (ξ*beta r) i v)
    (hp : Coarse.Part (recenter c x) (-c.2) (-8*r) (8*r) (N-c.2) (source J c i) v j f)
    (hb : Boxed r D j f) :
    -(μ.C D+1)*beta (8*r) ≤ earned (-8*r) (8*r) f := by
  have h₁ := h.span h.left h.right le_rfl (by linarith only [r.coe_nonneg]) le_rfl
  obtain ⟨g,hg,he,hl,_⟩ := h.clear.bound.bounded.join h.one h.allowed h₁
    (by push_cast; linarith only [r.coe_nonneg]) (expand h.pos h.one hb.start)
    (expand h.pos h.one hb.finish)
  obtain ⟨p,q,rfl,hp,rfl,_,hq⟩ := hp
  have hs := h.clear.full
  have hv := hs.concat (horizons_start _ _ _) (horizons_subset _ _ _ h.left)
    (horizons_subset _ _ _ h.right) h.before h₁.order hp hg
  have ht := hs.concat (horizons_start _ _ _) (horizons_subset _ _ _ h.right)
    (horizons_stop _ _ _) (h.before.trans h₁.order) h.after hv
    (by rwa [endpoint_append,he])
  have h₂ := Geometry.upper hs (horizons_start _ _ _)
    (horizons_subset _ _ _ (offset_zero c T)) (horizons_stop _ _ _) h.start h.stop hn.1 ht
  have h₃ := hn.2.2
  rw [Geometry.total,earned_append _ (8*r) _,earned_append _ (-8*r) _] at h₂ h₃
  have h₄ := beta_mono h.pos (show r ≤ 8*r from
    le_mul_of_one_le_left r.coe_nonneg (by norm_num))
  have h₅ := mul_le_mul_of_nonneg_right h.slack (beta_pos r).le
  linarith only [hl,h₂,h₃,h₄,h₅]

theorem piece (hn : Near J N c (recenter c x) (ξ*beta r) i v)
    (hr : Restricted (recenter c x) c N r D (source J c i) v)
    (ha : a ∈ relative c T) (hb : b ∈ relative c T) (hl : -8*(r:ℝ) ≤ a)
    (hab : a ≤ b) (hu : b ≤ 8*(r:ℝ))
    (hf : Coarse.Part (recenter c x) (-c.2) a b (N-c.2) (source J c i) v j f) :
    Boxed r D j f ∧ -allowance μ D * beta (8*r) ≤ earned a b f := by
  obtain ⟨k,w,hp,hw⟩ := hr
  have he := h.whole hn hp hw
  have hm := Matching.part_sub h.clear.full.toSound (horizons_start _ _ _)
    (horizons_stop _ _ _) (horizons_subset _ _ _ h.left) (horizons_subset _ _ _ h.right)
    (horizons_subset _ _ _ ha) (horizons_subset _ _ _ hb) h.before hl hab hu h.after hp hf
  refine ⟨Matching.boxed_part hm hw,?_⟩
  obtain ⟨p,q,rfl,hp,rfl,_,hq⟩ := hm
  have h₁ := h.clear.bound.bounded.cap h.one h.allowed
    (h.span h.left ha le_rfl hl (hab.trans hu)) hp (Or.inl (expand h.pos h.one hw.start))
  have hx := expand h.pos h.one hw.finish
  rw [endpoint_append,endpoint_append] at hx
  have h₂ := h.clear.bound.bounded.cap h.one h.allowed
    (h.span hb h.right (hl.trans hab) hu le_rfl) hq (Or.inr hx)
  rw [earned_append _ b _,earned_append _ a _] at he
  unfold allowance
  linarith only [he,h₁,h₂]

end Scope
end Discovery

end
end Nest

end Coordinates

end Response

end KPZ
