module

public import KPZ.NestTransport.Discovery
public import KPZ.NestReplace.Theorem

@[expose] public section

namespace KPZ

namespace Response

open Intervals

namespace Coordinates

namespace Nest

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {T : Set ℝ} {B A ξ γ u v K : ℝ} {r N : ℝ≥0} {e : Experiment} {z : Tile}
  {F : Set Input} {c : Center} {x y : Input} {G : Coarse.Frame} {D : Box}

theorem Discovered.retained (h : Discovered T B A ξ γ r N e z F c x)
    (hl : c.2-γ*r ≤ u) (hr : v ≤ c.2+γ*r) (hK : 20*K ≤ ξ*beta r)
    (hR : ∀ ⦃J⦄, J = e.A ∨ J = e.B →
      ∃ b, Replacement G T u v K D x y (Annulus.objective J N) b) : y ∈ F := by
  obtain ⟨a,ha,b,hb,h₀,hN,q,⟨_,_,hab,hside,hd⟩,J,hJ,
    i,p,j,w,k,f,l,g,hi,hj,hf,hg,hk,hz,h₁,h₂,he⟩ := h
  obtain ⟨o,hR⟩ := hR hJ
  have hs : b ≤ u ∨ v ≤ a := hside.imp (fun h => h.trans hl) (fun h => hr.trans h)
  obtain ⟨i',p',hp,hf'⟩ := hR.retain ha hb h₀ hab hN hs hi hf
  obtain ⟨j',w',hw,hg'⟩ := hR.retain ha hb h₀ hab hN hs hj hg
  have hm : ξ*beta r + 20*K ≤ 2*ξ*beta r := by linarith only [hK]
  apply hd hJ
  refine ⟨i',p',j',w',k,f,l,g,⟨hp.1,hp.2.trans (add_le_add le_rfl hm)⟩,
    ⟨hw.1,hw.2.trans (add_le_add le_rfl hm)⟩,hf',hg',hk,hz,h₁,h₂,?_⟩
  rw [← hR.same ha hb hab hs]
  exact he

end
end Nest

end Coordinates

end Response

end KPZ
