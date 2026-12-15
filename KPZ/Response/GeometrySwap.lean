module

public import KPZ.Response.GeometryOriginal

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

open Coarse Exposure

variable {ω : Slice} {x z : ℤ} {w t : List Move} {B : Box}

private theorem joined (h : inside B x w) (h' : inside B (endpoint x w) t) :
    inside B x (w++t) :=
  inside.of_visits fun _ hv => hv.append.elim (fun u => u.mem h) (fun u => u.mem h')

theorem Boxed.parts {r : ℝ≥0} {D : ℝ} (h : Boxed r D x (w++t)) :
    Boxed r D x w ∧ Boxed r D (endpoint x w) t := by
  constructor
  · rintro j ⟨u,v,rfl,rfl⟩
    exact h ⟨u,v++t,List.append_assoc ..,rfl⟩
  rintro j ⟨u,v,rfl,rfl⟩
  exact h ⟨w++u,v,(List.append_assoc ..).symm,endpoint_append ..⟩

private theorem swap (hc : Consistent ω) (h : ¬Apart ω x w z t) :
    ∃ f g, Segment ω x f ∧ Segment ω z g ∧ endpoint x f = endpoint z t ∧
      endpoint z g = endpoint x w ∧ score f + score g = score w + score t ∧
      ∀ ⦃r D⦄, Boxed r D x w → Boxed r D z t → Boxed r D x f ∧ Boxed r D z g := by
  obtain ⟨B,hw,ht,hm⟩ : ∃ B : Box, inside B x w ∧ inside B z t ∧ Meets x w z t (ω B) := by
    by_contra! hn
    exact h (((confined x w).and (confined z t)).mono fun B hB => hn B hB.1 hB.2)
  obtain ⟨p,q,l,s,f,g,i,hq,rfl,rfl,hl,hf,he,he',hu,hv⟩ := hm
  obtain ⟨h₁,h₂⟩ := hw.append
  obtain ⟨h₃,h₄⟩ := ht.append
  rw [he] at h₂
  rw [he'] at h₄
  refine ⟨l++g,f++s,(joined h₁ (by rwa [he])).segment hc ?_,
    (joined h₃ (by rwa [he'])).segment hc ?_,?_,?_,?_,?_⟩
  · rw [hq]
    exact hl.append (by rwa [he])
  · rw [hq]
    exact hf.append (by rwa [he'])
  · rw [endpoint_append,endpoint_append,he,he']
  · rw [endpoint_append,endpoint_append,he,he']
  · simp only [score_append]
    omega
  intro r D hu hv
  obtain ⟨hf,hg⟩ := hu.parts
  obtain ⟨hp,hq⟩ := hv.parts
  rw [he] at hg
  rw [he'] at hq
  exact ⟨hf.append (by rwa [he]),hp.append (by rwa [he'])⟩

theorem swap_segments (hc : Consistent ω) (h : ¬Apart ω x w z t) :
    ∃ f g, Segment ω x f ∧ Segment ω z g ∧ endpoint x f = endpoint z t ∧
      endpoint z g = endpoint x w ∧ score f + score g = score w + score t := by
  obtain ⟨f,g,hf,hg,he,he',hs,_⟩ := swap hc h
  exact ⟨f,g,hf,hg,he,he',hs⟩

theorem swap_boxed {a b D : ℝ} {r : ℝ≥0} (hc : Consistent ω) (h : ¬Apart ω x w z t)
    (hw : Boxed r D x w) (ht : Boxed r D z t) :
    ∃ f g, Segment ω x f ∧ Segment ω z g ∧ endpoint x f = endpoint z t ∧
      endpoint z g = endpoint x w ∧ earned a b f + earned a b g = earned a b w + earned a b t ∧
      Boxed r D x f ∧ Boxed r D z g := by
  obtain ⟨f,g,hf,hg,he,he',hs,hb⟩ := swap hc h
  refine ⟨f,g,hf,hg,he,he',?_,hb hw ht⟩
  unfold earned
  linarith only [show (score f:ℝ)+score g = score w+score t by exact_mod_cast hs]

theorem swap_earned {a b : ℝ} (hc : Consistent ω) (h : ¬Apart ω x w z t) :
    ∃ f g, Segment ω x f ∧ Segment ω z g ∧ endpoint x f = endpoint z t ∧
      endpoint z g = endpoint x w ∧ earned a b f + earned a b g = earned a b w + earned a b t := by
  obtain ⟨f,g,hf,hg,he,he',hs⟩ := swap_segments hc h
  refine ⟨f,g,hf,hg,he,he',?_⟩
  unfold earned
  linarith only [show (score f:ℝ)+score g = score w+score t by exact_mod_cast hs]

end Geometry

end Coordinates

end Response

end
end KPZ
