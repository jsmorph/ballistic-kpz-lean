module

public import KPZ.Response.NestClock
public import KPZ.Response.NestFailure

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

theorem Clock.segment (h : Clock c N T x) (ha : a ∈ T) (hb : b ∈ T) :
    Segment (read x a b) i w ↔ Segment (read (recenter c x) (a-c.2) (b-c.2)) (i-c.1) w := by
  rw [h.read_eq ha hb,field_segment]

private theorem translate_meeting {p : History} (h : Exposure.Meets i v j w p) (z : ℤ) :
    Exposure.Meets (i+z) v (j+z) w (p.map (Equiv.addRight z)) := by
  obtain ⟨p,s,f,g,k,l,o,rfl,rfl,rfl,hf,hk,h₁,h₂,hg,hl⟩ := h
  exact ⟨_,_,_,_,_,_,o+z,List.map_append,rfl,rfl,hf.shift z,hk.shift z,
    by rw [endpoint_shift,h₁],by rw [endpoint_shift,h₂],hg.shift z,hl.shift z⟩

theorem Clock.apart (h : Clock c N T x) (ha : a ∈ T) (hb : b ∈ T) :
    Coarse.Apart (read x a b) i v j w ↔
    Coarse.Apart (read (recenter c x) (a-c.2) (b-c.2)) (i-c.1) v (j-c.1) w := by
  rw [h.read_eq ha hb]
  let e := Equiv.addRight c.1
  constructor
  · intro ha'
    filter_upwards [(Force.boxes_tendsto e).eventually ha'] with B hB hm
    apply hB
    unfold field spaceMap timeline relabel
    rw [show boxes e.symm = (boxes e).symm from rfl,Equiv.symm_apply_apply]
    simpa [e] using translate_meeting hm c.1
  intro ha'
  filter_upwards [(Force.boxes_tendsto e.symm).eventually ha'] with B hB hm
  apply hB
  simpa [field,spaceMap,timeline,relabel,List.map_map,Function.comp_def,e,sub_eq_add_neg]
    using translate_meeting hm (-c.1)

theorem Clock.value (h : Clock c N T x) (h₀ : 0 ∈ T) (ht : c.2 ∈ T) (hN : (N:ℝ) ∈ T)
    (hs : 0 ≤ c.2) (he : c.2 ≤ N) (J : Prizes) :
    (Annulus.objective J N).maximum x = Geometry.value J N c (recenter c x) := by
  have ha : -c.2 ∈ relative c T := by simpa using offset_mem c h₀
  have hb : 0 ∈ relative c T := by simpa using offset_mem c ht
  rw [Geometry.value_eq h.centered ha hb (offset_mem c hN) hs he]
  simp only [Annulus.objective,h.read_eq h₀ hN,zero_sub]

theorem Clock.near (h : Clock c N T x) (h₀ : 0 ∈ T) (ht : c.2 ∈ T) (hN : (N:ℝ) ∈ T)
    (hs : 0 ≤ c.2) (he : c.2 ≤ N) :
    (Annulus.objective J N).Near x L i w ↔ Geometry.Near J N c (recenter c x) L i w := by
  rw [Coarse.Problem.Near,h.value h₀ ht hN hs he]
  have ht' : ((N:ℝ)-c.2) - -c.2 = N := by ring
  simp only [Coarse.Problem.Admits,Coarse.Problem.total,Annulus.objective,
    Geometry.Near,Geometry.total,source,h.segment h₀ hN,zero_sub,Band.earned,sub_zero,ht',
    Set.mem_univ,and_true,add_zero,and_assoc,Finset.mem_coe]

end
end Nest

end Coordinates

end Response

end KPZ
