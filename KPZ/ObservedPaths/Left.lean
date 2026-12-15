module

public import KPZ.ObservedPaths.Winner

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

variable {f : ℤ → ℝ} {J : Prices}

private def Best (f : ℤ → ℝ) (x : ℤ) (w : List Move) (r : History) :=
  ∀ u, Path r x u → value f x u ≤ value f x w

private def First (f : ℤ → ℝ) (x : ℤ) (w : List Move) (r : History) :=
  ∀ u, Path r x u → value f x u < value f x w ∨
    value f x u = value f x w ∧ key u ≤ key w

private theorem value_cons (f : ℤ → ℝ) (x : ℤ) (a : Move) (w : List Move) :
    value f x (a::w) = a.reward + value f (a.dest x) w := by
  simp [value,endpoint,score,add_assoc]

private theorem First.skip (h : First f x w (i::r)) (hi : i ≠ x) : First f x w r :=
  fun u hu => h u (.skip hi hu)

private theorem Best.skip (h : Best f x w (i::r)) (hi : i ≠ x) : Best f x w r :=
  fun u hu => h u (.skip hi hu)

private theorem First.act (h : First f x (a::w) (x::r)) :
    First f (a.dest x) w r := by
  intro u hu
  have hh := h (a::u) (.act a hu)
  simp [value_cons] at hh
  refine hh.imp_right fun ⟨he,hk⟩ => ⟨he,?_⟩
  simp only [key,List.map_cons] at hk
  rcases hk.eq_or_lt with h|h
  · exact (List.cons.inj h).2.le
  exact ((List.cons_lt_cons_iff.mp h).resolve_left (lt_irrefl _)).2.le

private theorem Best.act (h : Best f x (a::w) (x::r)) :
    Best f (a.dest x) w r := by
  intro u hu
  simpa [value_cons] using h (a::u) (.act a hu)

private theorem First.dest (hw : First f x (a::w) (x::r)) (hu : Best f x (b::u) (x::r))
    (hp : Path (x::r) x (a::w)) (hq : Path (x::r) x (b::u)) :
    a.dest x ≤ b.dest x := by
  have hk := ((hw _ hq).resolve_left (not_lt.mpr (hu _ hp))).2
  simp only [key,List.map_cons] at hk
  have h : a.dest 0 ≤ b.dest 0 := by
    rcases hk.eq_or_lt with h|h
    · exact (neg_injective (List.cons.inj h).1).ge
    rcases List.cons_lt_cons_iff.mp h with he|⟨he,_⟩ <;> omega
  cases a <;> cases b <;> simp [Move.dest] at h ⊢
  omega

private theorem ordered (h : x ≤ y)
    (hp : Path r x p) (hq : Path r y q)
    (hw : First f x (p++w) (r++s)) (hu : Best f y (q++u) (r++s))
    (h₁ : Path s (endpoint x p) w) (h₂ : Path s (endpoint y q) u) :
    endpoint x p ≤ endpoint y q := by
  induction r generalizing x y p q with
  | nil => cases hp; cases hq; exact h
  | cons z r ih =>
    cases hp with
    | skip hx hp =>
      cases hq with
      | skip hy hq => exact ih h hp hq (hw.skip hx) (hu.skip hy) h₁ h₂
      | act b hq =>
        have hh : x ≤ b.dest z := by cases b <;> simp [Move.dest] <;> omega
        exact ih (x := x) (y := b.dest z) hh hp hq (hw.skip hx) hu.act h₁ h₂
    | act a hp =>
      cases hq with
      | skip hy hq =>
        have hh : a.dest z ≤ y := by cases a <;> simp [Move.dest] <;> omega
        exact ih (x := a.dest z) (y := y) hh hp hq hw.act (hu.skip hy) h₁ h₂
      | act b hq =>
        have h₃ := (Path.act a hp).append (q := w) h₁
        have h₄ := (Path.act b hq).append (q := u) h₂
        have hab := First.dest hw hu h₃ h₄
        exact ih (x := a.dest z) (y := b.dest z) hab hp hq hw.act hu.act h₁ h₂

/-- Lexicographic preference for the earlier left turn gives the pointwise
leftmost optimal path at every cut of the clock word. -/
theorem Winner.left (h : Winner J x (p++w) (r++s)) (g : Maximal J y (q++u) (r++s))
    (hp : Path r x p) (hq : Path r y q) : endpoint x p ≤ endpoint y q := by
  have h₀ := rank_order.mp (h.2.2 y g.1 _ g.2.1)
  have h₁ := (h₀.resolve_left (not_lt.mpr (g.2.2 _ h.1 _ h.2.1))).2
  obtain ⟨p',w',he,hp',hw'⟩ := h.2.1.split
  obtain ⟨rfl,rfl⟩ := matching_prefix hp hp' he
  obtain ⟨q',u',hg,hq',hu'⟩ := g.2.1.split
  obtain ⟨rfl,rfl⟩ := matching_prefix hq hq' hg
  apply ordered (f := J.exit) (h₁.elim LT.lt.le (fun h => h.1.le)) hp hq _ _ hw' hu'
  · intro v hv
    simpa [Prices.total] using rank_order.mp (h.2.2 x h.1 v hv)
  intro v hv
  simpa [Prices.total] using g.2.2 y g.1 v hv

end
end KPZ.ObservedPaths
