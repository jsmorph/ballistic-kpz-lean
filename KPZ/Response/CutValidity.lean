module

public import KPZ.Response.Link

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals

namespace Marks

theorem depth_join {p : Slices} (h : ∀ x, FiniteDepth p.1 x)
    (h' : ∀ x, FiniteDepth p.2 x) (x : ℤ) : FiniteDepth (join p) x := by
  obtain ⟨k,hk⟩ := h x
  choose m hm using h'
  refine ⟨k + (window x k).sup m,fun B => ?_⟩
  obtain ⟨w,hw,he⟩ := depth_attained ((join p) B) x
  obtain ⟨u,v,rfl,hu,hv⟩ := Path.split (r := p.1 B) (s := p.2 B) hw
  have h₁ := hu.le_depth.trans (hk B)
  have hy : endpoint x u ∈ window x k := by
    rw [mem_window]
    exact (Nat.le_add_right _ (score u)).trans ((decision_bound x u).trans h₁)
  rw [he,List.length_append]
  exact add_le_add h₁ (hv.le_depth.trans ((hm _ B).trans (Finset.le_sup (f := m) hy)))

theorem of_depth {p : Slices} (hc : Coherent p)
    (h : ∀ x, FiniteDepth p.1 x) (h' : ∀ x, FiniteDepth p.2 x) : Marked p :=
  ⟨hc,fun j => depth_join (p := before j p) h
    (depth_join (p := (ring j,p.2)) (ring_depth j) h')⟩

theorem marked_product (s t : ℝ≥0) :
    ∀ᵐ p ∂(clocks s).prod (clocks t), Marked p :=
  ((measurePreserving_fst.quasiMeasurePreserving.ae
    ((clocks_consistent s).and (finite_depth s))).and
      (measurePreserving_snd.quasiMeasurePreserving.ae
        ((clocks_consistent t).and (finite_depth t)))).mono
          fun _ h => of_depth ⟨h.1.1,h.2.1⟩ h.1.2 h.2.2

theorem marked_at (N : ℝ≥0) (s : ℝ) : ∀ᵐ p ∂cutsLaw N s, Marked p :=
  marked_product _ _

end Marks

end Response

end
end KPZ
