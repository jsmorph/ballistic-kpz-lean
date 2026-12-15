module

public import KPZ.Response.GeometryField

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Geometry

open Band

variable {S : Set ℝ} {y : Input} {c : Center} {N : ℝ≥0}
    {J : Prizes} {i : ℤ} {w : List Move}

theorem field_join (h : Annulus.Sampled S y) (ha : -c.2 ∈ S) (h₀ : 0 ∈ S)
    (hb : (N:ℝ)-c.2 ∈ S) (hs : 0 ≤ c.2) (ht : c.2 ≤ N) :
    KPZ.join (cuts N (c,y)) = field c.1 y (-c.2,N-c.2) := by
  have hj : read y (-c.2) (N-c.2) =
      KPZ.join (read y (-c.2) 0, read y 0 (N-c.2)) :=
    funext (h.mesh.append ha h₀ hb (neg_nonpos.mpr hs) (sub_nonneg.mpr ht))
  simp only [cuts,field_eq,hj,relabel_join]

theorem value_eq (h : Annulus.Sampled S y) (ha : -c.2 ∈ S) (h₀ : 0 ∈ S)
    (hb : (N:ℝ)-c.2 ∈ S) (hs : 0 ≤ c.2) (ht : c.2 ≤ N) (J : Prizes) :
    value J N c y = J.free (field c.1 y (-c.2,N-c.2)) - speed*N := by
  rw [value,field_join h ha h₀ hb hs ht]

theorem upper (h : Annulus.Sampled S y) (ha : -c.2 ∈ S) (h₀ : 0 ∈ S)
    (hb : (N:ℝ)-c.2 ∈ S) (hs : 0 ≤ c.2) (ht : c.2 ≤ N)
    (hi : i ∈ J.indices) (hw : Segment (read y (-c.2) (N-c.2)) (source J c i) w) :
    total J N c i w ≤ value J N c y := by
  have h₁ := le_flat (x := J.site i) (z := c.1) h ha hb hw
  have h₂ := J.le_free hi (field c.1 y (-c.2,N-c.2))
  rw [value_eq h ha h₀ hb hs ht,total,earned]
  linarith only [h₁,h₂]

theorem attained (h : Annulus.Sampled S y) (ha : -c.2 ∈ S) (h₀ : 0 ∈ S)
    (hb : (N:ℝ)-c.2 ∈ S) (hs : 0 ≤ c.2) (ht : c.2 ≤ N) (J : Prizes) :
    ∃ i w, Near J N c y 0 i w := by
  obtain ⟨i,hi,he⟩ := J.free_attained (field c.1 y (-c.2,N-c.2))
  obtain ⟨w,hw,hv⟩ := flat_at h ha hb (J.site i) c.1
  refine ⟨i,w,hi,hw,?_⟩
  rw [value_eq h ha h₀ hb hs ht,he,total,earned,hv]
  linarith

end Geometry

end Coordinates

end Response

end
end KPZ
