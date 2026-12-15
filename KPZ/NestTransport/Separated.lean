module

public import KPZ.NestTransport.Motion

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

theorem apart {l s : ℝ} {o : ℤ} {g : List Move} (hs : Window r c T a b)
    (hl : l ∈ relative c T) (hr : s ∈ relative c T)
    (hl' : -c.2 ≤ l) (hla : l ≤ a-c.2) (hbs : b-c.2 ≤ s) (hr' : s ≤ N-c.2)
    (hv : Coarse.Part (recenter c x) (-c.2) l s (N-c.2) i v k p)
    (hf : Coarse.Part (recenter c x) (-c.2) (a-c.2) (b-c.2) (N-c.2) i v j f)
    {i' j' : ℤ} {q : List Move}
    (hw : Coarse.Part (recenter c x) (-c.2) l s (N-c.2) i' w o q)
    (hg : Coarse.Part (recenter c x) (-c.2) (a-c.2) (b-c.2) (N-c.2) i' w j' g)
    (hn : Coarse.Apart (read (recenter c x) l s) k p o q) :
    Coarse.Apart (read (recenter c x) (a-c.2) (b-c.2)) j f j' g := by
  have ha := offset_mem c hs.left
  have hb := offset_mem c hs.right
  have hab : a-c.2 ≤ b-c.2 := sub_le_sub hs.order le_rfl
  have hu := horizons_subset (relative c T) c N
  have h₁ := Matching.part_sub h.clear.full.toSound (horizons_start _ _ _)
    (horizons_stop _ _ _) (hu hl) (hu hr) (hu ha) (hu hb) hl' hla hab hbs hr' hv hf
  have h₂ := Matching.part_sub h.clear.full.toSound (horizons_start _ _ _)
    (horizons_stop _ _ _) (hu hl) (hu hr) (hu ha) (hu hb) hl' hla hab hbs hr' hw hg
  exact h₁.apart h₂ h.clear.centered.toSound hl ha hb hr hla hab hbs hn

theorem meeting {δ : ℝ} (hiT : ∀ k : ℤ, (k:ℝ) ∈ T) (hS : ∀ s ∈ S, s+c.2 ∈ T)
    (ht : |(z.1:ℝ)-c.2| ≤ (r:ℝ)/8) (hz : |(z.2:ℝ)-c.1| ≤ spatialWidth r)
    (hd : DetectsAt (D+1) (8*allowance μ D) ξ γ δ r N e z F none)
    (hJ : J = e.A ∨ J = e.B) (hf : Failed S N r D ξ none J (c,recenter c x)) :
    Discovered T (D+1) (8*allowance μ D) ξ γ r N e z F c x := by
  obtain ⟨i,v,j,w,hi,hj,hv,hw,l,hl,s,hs,h₁,h₂,h₃,o,p,o',q,hp,hq,hn⟩ := hf
  have hl' : l ∈ relative c T := by simpa using offset_mem c (hS l hl)
  have hs' : s ∈ relative c T := by simpa using offset_mem c (hS s hs)
  obtain ⟨a,b,ha,hb,hdet⟩ := (hd _ ht).1 rfl (l+c.2) (s+c.2)
    (by linarith only [h₁]) (by linarith only [h₂]) (by linarith only [h₃])
  have hwin : Window r c T a b := ⟨hdet.1.elim fun n he => he.symm ▸ hiT n,
    hdet.2.1.elim fun n he => he.symm ▸ hiT n,by linarith only [h₁,ha,r.coe_nonneg],
    hdet.2.2.1,by linarith only [h₃,hb,r.coe_nonneg]⟩
  obtain ⟨l',f,hf⟩ := h.portion hwin hi
  obtain ⟨s',g,hg⟩ := h.portion hwin hj
  refine h.found hwin hz hdet hJ hi hj hv hw hf hg ?_
  exact h.apart hwin hl' hs' (by linarith only [h₁,h.before,r.coe_nonneg])
    (by linarith only [ha]) (by linarith only [hb])
    (by linarith only [h₃,h.after,r.coe_nonneg]) hp hf hq hg hn

end Scope
end Discovery

end
end Nest

end Coordinates

end Response

end KPZ
