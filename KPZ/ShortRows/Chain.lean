module

public import KPZ.ShortRows.Data

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {X : Type} {arc toll : X → X → ℝ → Prop} {a b c d : X} {g h k : ℝ}

/-- An arc follows a single prescription.  Distinct arcs are separated by
a gap that pays for a change of line or an excursion from the common box. -/
inductive Chain (arc toll : X → X → ℝ → Prop) : X → X → ℝ → Prop
  | single {a b : X} {g : ℝ} : arc a b g → Chain arc toll a b g
  | split {a b c d : X} {g h k : ℝ} : Chain arc toll a b g → toll b c h → Chain arc toll c d k →
      Chain arc toll a d (g+h+k)

namespace Chain

theorem append (left : Chain arc toll a b g) (right : Chain arc toll c d k)
    (gap : toll b c h ∨ ∀ ⦃x y l m⦄, arc x b l → arc c y m → arc x y (l+h+m)) :
    Chain arc toll a d (g+h+k) := by
  rcases gap with hg|hg
  · exact .split left hg right
  induction left with
  | @single a b g step =>
    induction right with
    | single st => exact .single (hg step st)
    | @split c x y d l m n lc mid rd ih _ =>
      rw [← add_assoc,← add_assoc]
      exact .split (ih hg) mid rd
  | @split a x y b l m n la mid rb _ ih =>
    rw [add_assoc (l+m),add_assoc (l+m)]
    exact .split la mid (ih hg)

theorem price {P : X → ℝ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (step : ∀ ⦃x y l⦄, arc x y l → l ≤ P y - P x + u)
    (gap : ∀ ⦃x y l⦄, toll x y l → l ≤ P y - P x - (2*u+v))
    (h : Chain arc toll a b g) :
    g ≤ P b - P a + u ∧ (arc a b g ∨ g ≤ P b - P a - v) := by
  induction h with
  | single hs => exact ⟨step hs,.inl hs⟩
  | split _ hg _ ih₁ ih₂ =>
    have ht := gap hg
    exact ⟨by linarith [ih₁.1,ih₂.1],.inr (by linarith [ih₁.1,ih₂.1])⟩

end Chain

end
end KPZ.ShortRows
