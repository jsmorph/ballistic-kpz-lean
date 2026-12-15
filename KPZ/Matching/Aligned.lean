module

public import KPZ.Matching.Four

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {w : Window} {ℓ : ℕ} {R : Set ℝ}
    {s : Row → ℝ} {Y Z U : Pair} {y z u : Input} {a b D δ H e p C η L : ℝ}
    {m x : ℤ}

variable {i j : Bool}

variable {f g : Experiment} {q : Points} {r₀ : Bool → ℝ}

theorem first (w : Window) (q : Points) : selection w q false false = q.1 := by
  rw [selection,assignment_self]
  rfl

theorem second (w : Window) (q : Points) : selection w q true true = q.2 := by
  rw [selection,assignment_self]
  rfl

theorem first_swap (w : Window) (q : Points) :
    selection w q false true = (exchange w.box q).1 := rfl

theorem second_swap (w : Window) (q : Points) :
    selection w q true false = (exchange w.box q).2 := rfl

theorem Dyadic.aligned {q' : Points} (h : Dyadic T w ℓ) (ht : T.Fine) (hL : 5*L ≤ T.τ*T.Z)
    (P : Seeds T N f g q r₀) (hs : ∀ k, 10*T.H ≤ s k)
    (he : Same (Recipe.Config.scope ℓ w)ᶜ (group q).2 (group q').2)
    (hc : (group q').1 = (group q).1)
    (hw : Wins (fun i => (P i).data) T.S T.H T.e w s (group q).2 (group q').2)
    (ho : Every w (Prepared T.S N) (replace w.hole q U))
    (hn : Every w (Prepared T.S N) (replace w.hole q' U))
    (hl : Every w (regularRows T) (replace w.hole q U)) :
    Coordinates.Aligned f g N L w q (replace w.hole q' U) := by
  have hu (i j : Bool) : Within (pick i (f,g)) N L w (selection w (replace w.hole q' U) i j) ∧
      Agree (pick i (f,g)) (pick j (f,g)) N w (selection w (replace w.hole q' U) i j)
        (pick j q) := by
    have hE := h.change ht P hs he hc hw ho hn hl i j
    simp only [selection,replace,group_pack,hc]
    exact ⟨hE.within h.toCovers hL,by cases j <;> exact hE.agree h.toCovers⟩
  have h₁ := hu false false
  have h₂ := hu true true
  have h₃ := hu false true
  have h₄ := hu true false
  rw [first] at h₁
  rw [second] at h₂
  rw [first_swap] at h₃
  rw [second_swap] at h₄
  exact ⟨⟨h₁.1,h₂.1⟩,⟨h₃.1,h₄.1⟩,⟨h₁.2.symm,h₂.2.symm⟩,h₄.2.symm,h₃.2⟩

end
end KPZ.Matching
