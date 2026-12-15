module

public import KPZ.Response.OverlapReads
public import KPZ.Response.Avoidance

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Rings

/-- Both paths take their next decision at the same occurrence of a ring. -/
def Shared (x : ℤ) (w : List Move) (z : ℤ) (v : List Move) (r : History) : Prop :=
  ∃ p s a b c d i, r = p ++ i :: s ∧ w = a ++ b ∧ v = c ++ d ∧
    Path p x a ∧ Path p z c ∧ endpoint x a = i ∧ endpoint z c = i ∧
    Path (i::s) i b ∧ Path (i::s) i d

variable {x z : ℤ} {u v w a b : List Move} {p r : History}

theorem Shared.meets (h : Shared x w z v r) : Exposure.Meets x w z v r := by
  obtain ⟨p,s,a,b,c,d,i,h⟩ := h
  exact ⟨p,i::s,a,b,c,d,i,h⟩

theorem Shared.prepend (h : Shared (endpoint x a) w (endpoint z b) v r)
    (ha : Path p x a) (hb : Path p z b) :
    Shared x (a++w) z (b++v) (p++r) := by
  obtain ⟨q,s,c,d,e,f,i,rfl,rfl,rfl,hc,he,h₁,h₂,hd,hf⟩ := h
  exact ⟨p++q,s,a++c,d,b++e,f,i,(List.append_assoc ..).symm,
    (List.append_assoc ..).symm,(List.append_assoc ..).symm,ha.append hc,hb.append he,
    (endpoint_append ..).trans h₁,(endpoint_append ..).trans h₂,hd,hf⟩

private theorem first_letter {i : ℤ} (h : Path [i] x u) (he : i ≠ x) : u = [] := by
  cases h with
  | skip _ h => cases h; rfl
  | act => exact (he rfl).elim

theorem separate_paths (hw : Path r x w) (hv : Path r z v) (h : ¬Shared x w z v r) :
    ∃ s t, Separate r s t ∧ Path s x w ∧ Path t z v := by
  induction r generalizing x z w v with
  | nil => exact ⟨[],[],.nil,hw,hv⟩
  | cons i r ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := (show Path ([i]++r) x w from hw).split
    obtain ⟨c,d,rfl,hc,hd⟩ := (show Path ([i]++r) z v from hv).split
    obtain ⟨s,t,hs,h₁,h₂⟩ := ih hb hd (fun h' => h (h'.prepend ha hc))
    by_cases hi : i = x
    · have he : i ≠ z := by
        rintro rfl
        subst x
        exact h ⟨[],r,[],_,[],_,i,rfl,rfl,rfl,.nil _,.nil _,rfl,rfl,hw,hv⟩
      have hh := first_letter hc he
      refine ⟨i::s,t,.left i hs,ha.append h₁,?_⟩
      simpa [hh,endpoint] using h₂
    have hh := first_letter ha hi
    refine ⟨s,i::t,.right i hs,?_,hc.append h₂⟩
    simpa [hh,endpoint] using h₁

end Rings

end Coordinates

end Response

end
end KPZ
