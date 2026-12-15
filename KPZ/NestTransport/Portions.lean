module

public import KPZ.NestTransport.Basic
public import KPZ.Matching.Pieces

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
variable {u d : ℝ} {k : ℤ}

theorem Clock.part (h : Clock c N T x) (hu : u ∈ T) (ha : a ∈ T) (hb : b ∈ T)
    (hd : d ∈ T) :
    Coarse.Part x u a b d i v j w ↔ Coarse.Part (recenter c x)
      (u-c.2) (a-c.2) (b-c.2) (d-c.2) (i-c.1) v (j-c.1) w := by
  simp only [Coarse.Part,h.segment hu ha,h.segment ha hb,h.segment hb hd,
    sub_eq_add_neg,endpoint_shift,add_left_inj]

theorem position_unique (h : Position x u i v a j) (h' : Position x u i v a k) : j = k := by
  obtain ⟨p,q,rfl,hp,rfl⟩ := h
  obtain ⟨f,g,he,hf,rfl⟩ := h'
  exact congrArg _ (Matching.matching_prefix hp hf he).1

theorem left_position (h : Coarse.Part x u a b d i v j w) : Position x u i v a j := by
  obtain ⟨p,q,rfl,hp,rfl,_,_⟩ := h
  exact ⟨p,w++q,List.append_assoc ..,hp,rfl⟩

theorem right_position (h : Coarse.Part x u a b d i v j w) (hs : Coarse.Sound T x)
    (hu : u ∈ T) (ha : a ∈ T) (hb : b ∈ T) (hua : u ≤ a) (hab : a ≤ b) :
    Position x u i v b (endpoint j w) := by
  obtain ⟨p,q,rfl,hp,rfl,hw,_⟩ := h
  exact ⟨p++w,q,rfl,hs.concat hu ha hb hua hab hp hw,endpoint_append ..⟩

end
end Nest

end Coordinates

end Response

end KPZ
