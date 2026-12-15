module

public import KPZ.ReferenceSpatial.Planar

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}

theorem monge (z : Environment) (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ l)
    (hl : l ≤ i+m) :
    point z i m l + point z j m k ≤ point z i m k + point z j m l := by
  obtain ⟨f,hf⟩ := optimal z (hi.trans (hj.trans hk)) hl
  obtain ⟨g,hg⟩ := optimal z hj (show k ≤ j+m by omega)
  have h₁ : Route (f ⊓ g) i k m := by
    refine ⟨(congrArg₂ min hf.initial hg.initial).trans (min_eq_left hi),
      (congrArg₂ min hf.terminal hg.terminal).trans (min_eq_right hk),?_⟩
    intro r hr
    have ha := hf.step _ hr
    have hb := hg.step _ hr
    simp only [Pi.inf_apply]
    omega
  have h₂ : Route (f ⊔ g) j l m := by
    refine ⟨(congrArg₂ max hf.initial hg.initial).trans (max_eq_right hi),
      (congrArg₂ max hf.terminal hg.terminal).trans (max_eq_left hk),?_⟩
    intro r hr
    have ha := hf.step _ hr
    have hb := hg.step _ hr
    simp only [Pi.sup_apply]
    omega
  rw [← hf.score,← hg.score,← price_order]
  exact add_le_add (h₁.bound z) (h₂.bound z)

end
end KPZ.ReferenceSpatial
