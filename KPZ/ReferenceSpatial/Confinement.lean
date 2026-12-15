module

public import KPZ.ReferenceSpatial.Escape

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}

theorem confined_shift (i : ℤ) (h : Confined (-m) m B (moveField (i+m) z)) :
    Confined i m B z := by
  obtain ⟨f,hf,hb⟩ := h
  let g : Track := fun t => f t + (i+m)
  have hg : Route g i (m+i) (2*m) := by
    refine ⟨?_,?_,fun k hk => ?_⟩
    · unfold g
      rw [hf.initial]
      ring
    · unfold g
      rw [hf.terminal]
      ring
    unfold g
    have := hf.step k hk
    omega
  refine ⟨g,⟨hg,?_⟩,fun t ht => ?_⟩
  · change price (moveField (i+m) z) f (2*m) = _
    rw [hf.score,point_move,show -(m:ℤ)+(i+m) = i by ring,
      show (m:ℤ)+ -m+(i+m) = m+i by ring]
  unfold g
  have hu := hb t ht
  push_cast at hu ⊢
  convert hu using 2
  ring

theorem Confined.mono (h : Confined i m B z) (hb : B ≤ C) : Confined i m C z := by
  obtain ⟨f,hf,ha⟩ := h
  exact ⟨f,hf,fun t ht => (ha t ht).trans hb⟩

open Comparison.Endpoint

theorem confinement {δ : ℝ} (hD : 2 ≤ D) (hm : (2*m+1:ℝ) ≤ D^3) (u : ℝ)
    (hs : Except field δ (fun z => -2*(A*D) ≤ Reference.point z 0 (2*m) m)) (i : ℤ) :
    Except field (δ+16*exp (-u)) (Confined i m (4+2*threshold A D u)) := by
  have he : Except field (8*exp (-u)) (fun z => z ∉ High m (A*D) (threshold A D u)) := by
    simpa [Comparison.Endpoint.Except] using high_bound hD hm A u
  have hh := (hs.pull (moveField_law (-m))).and (he.and (he.pull (turn_law m)))
  apply ((hh.pull (moveField_law (i+m))).mono (by linarith :
    δ+(8*exp (-u)+8*exp (-u)) ≤ δ+16*exp (-u))).imp
  rintro z ⟨hz,h₁,h₂⟩
  rw [point_move,zero_add,add_neg_cancel] at hz
  exact confined_shift i (confined_of_low hz h₁ h₂)

end
end KPZ.ReferenceSpatial
