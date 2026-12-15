module

public import KPZ.Response.BandPosition

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

variable {u v a b p q H : ℝ} {y : Input} {B D : Box} {S : Set ℝ}
    {x z i j : ℤ} {w t g f : List Move} {n m : ℕ} {r s : History}

def Uses (r : History) (x : ℤ) (w : List Move) (n : ℕ) : Prop :=
  ∃ l d e h k, r = l ++ k::d ∧ w = e ++ h ∧ l.length = n ∧
    Path l x e ∧ endpoint x e = k ∧ Path (k::d) k h

theorem Uses.length_lt (h : Uses r x w n) : n < r.length := by
  obtain ⟨l,d,_,_,_,rfl,_,rfl,_⟩ := h
  simp

theorem Through.uses (h : Through y B a p q b x w i g) (hm : Mesh S y)
    (ha : a ∈ S) (hp : p ∈ S) (hq : q ∈ S) (hb : b ∈ S)
    (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b)
    (hu : Uses (read y p q B) i g n) :
    Uses (read y a b B) x w ((read y a p B).length+n) := by
  obtain ⟨l,d,e,f,k,he,hg,rfl,hl,hd,hf⟩ := hu
  obtain ⟨L,R,rfl,hL,rfl,_,hR⟩ := h
  rw [hg,endpoint_append,hd] at hR
  rw [hm.append ha hq hb (hap.trans hpq) hqb,hm.append ha hp hq hap hpq,he,hg]
  refine ⟨read y a p B ++ l,d ++ read y q b B,L++e,f++R,k,
    by simp,by simp,by simp,hL.append hl,by rw [endpoint_append,hd],?_⟩
  exact hf.append hR

theorem through_shared (hm : Mesh S y) (ha : a ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (hb : b ∈ S) (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b)
    (h : Through y B a p q b x w i g)
    (hs : Rings.Shared i g j f (read y p q B)) :
    ∃ n, Uses (read y a b B) x w ((read y a p B).length+n) ∧
      Uses (read y p q B) j f n := by
  obtain ⟨l,d,e,g',e',f',k,he,hg,hf,hl,hl',hd,hd',ht,ht'⟩ := hs
  exact ⟨l.length,h.uses hm ha hp hq hb hap hpq hqb ⟨l,d,e,g',k,he,hg,rfl,hl,hd,ht⟩,
    l,d,e',f',k,he,hf,rfl,hl',hd',ht'⟩

/-- Positions count occurrences from the start of the same list.  Two
successive rings at the same site therefore have distinct indices. -/
theorem common.marked (h : common u v D H y) (huv : u ≤ v) (hy : Regular y)
    (hm : Mesh S y) (hg : grid u v ⊆ S) (hB : B ⊆ D)
    (h₁ : Positioned u v B H y n r x w) (h₂ : Positioned u v B H y m s z t) :
    ∃ k l, n+k = m+l ∧ Uses r x w k ∧ Uses s z t l := by
  obtain ⟨M,hM,h'⟩ := h.strict
  obtain ⟨a,ha,b,hb,hab,hn,rfl,h₃⟩ := h₁.approx M hM
  obtain ⟨c,hc,d,hd,hcd,hm',rfl,h₄⟩ := h₂.approx M hM
  have hu := (grid_bounds huv ha).1
  have hu' := (grid_bounds huv hc).1
  obtain ⟨h₅,i,g,j,f,hr,hs,ht⟩ :=
    h'.paths hy hm hB (hg ha) (hg hb) (hg hc) (hg hd) hu hab
      (grid_bounds huv hb).2 hu' hcd (grid_bounds huv hd).2
      h₁.start h₁.finish h₃ h₂.start h₂.finish h₄ h₁.path h₂.path
  have hp : max a c ∈ S :=
    (max_choice a c).elim (fun h => h.symm ▸ hg ha) (fun h => h.symm ▸ hg hc)
  have hq : min b d ∈ S :=
    (min_choice b d).elim (fun h => h.symm ▸ hg hb) (fun h => h.symm ▸ hg hd)
  obtain ⟨l,hl,hk⟩ := through_shared hm (hg ha) hp hq (hg hb)
    (le_max_left _ _) h₅.le (min_le_left _ _) hr ht
  refine ⟨_,_,?_,hl,hs.uses hm (hg hc) hp hq (hg hd)
    (le_max_right _ _) h₅.le (min_le_right _ _) hk⟩
  have he := hg (grid_left u v)
  rw [← hn,← hm',← add_assoc,← add_assoc,← List.length_append,← List.length_append,
    ← hm.append he (hg ha) hp hu (le_max_left _ _),
    ← hm.append he (hg hc) hp hu' (le_max_right _ _)]

end Band

end Coordinates

end Response

end
end KPZ
