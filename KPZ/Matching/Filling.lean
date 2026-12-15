module

public import KPZ.Matching.RowsTime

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

abbrev placed (w : Window) (i j : Bool) (Y U : Pair) :=
  assignment w.box i j (refill w.hole Y U)

theorem refill_pick (S : Set Tile) (Y U : Pair) (i : Bool) :
    pick i (refill S Y U) = fill S (pick i Y) (pick i U) := by
  cases i <;> rfl

theorem retain_outer {q : Tile} (hq : q ∉ w.box) :
    placed w i j Y U q = pick i Y q := by
  unfold placed assignment
  rw [fill_outside hq,refill_pick,fill_outside (fun h => hq (w.subset h))]

theorem retain_inner {q : Tile} (hq : q ∈ w.box) (hq' : q ∉ w.hole) :
    placed w i j Y U q = pick j Y q := by
  unfold placed assignment
  rw [fill_inside hq,refill_pick,fill_outside hq']

theorem refill_same {S G : Set Tile} (U : Pair) (h : Same G Y Z) :
    Same G (refill S Y U) (refill S Z U) := by
  have hh (i : Bool) : Set.EqOn (pick i (refill S Y U)) (pick i (refill S Z U)) G := by
    rw [refill_pick,refill_pick]
    intro q hq
    by_cases hs : q ∈ S
    · rw [fill_inside hs,fill_inside hs]
    · rw [fill_outside hs,fill_outside hs,pick_same h i hq]
  exact ⟨hh false,hh true⟩

theorem Dyadic.retain (h : Dyadic T w ℓ) (hs : Same (Recipe.Config.scope ℓ w)ᶜ Y Z)
    (U : Pair) (i j : Bool)
    (ha : b ≤ -2*T.r ∨ 2*(T.r:ℝ) ≤ a ∨ -(T.r:ℝ)/2 ≤ a ∧ b ≤ (T.r:ℝ)/2) :
    read (placed w i j Z U) a b = read (placed w i j Y U) a b := by
  funext B
  apply local_read
  intro m hm hn x _
  apply Eq.symm
  apply assignment_same (refill_same U hs) w.box i j
  intro hr
  obtain ⟨h₁,h₂,h₃⟩ := h.active (m := m) (x := x) hr.1
  rcases ha with ha|ha|ha <;> rcases h₃ with h₃|h₃ <;>
    linarith only [tile_after hm,tile_before hn,h₁,h₂,h₃,ha]

theorem Covers.outer (h : Covers T w) (ha : b ≤ -(T.r:ℝ) ∨ T.r ≤ a) :
    read (placed w i j Y U) a b = read (pick i Y) a b :=
  funext fun _ => local_read (fun _ hm hn _ _ => retain_outer (h.out hm hn ha))

theorem Covers.far (h : Covers T w) (m : ℤ) (hx : ¬ NearZero T.r T.D x) :
    placed w i j Y U (m,x) = pick i Y (m,x) :=
  retain_outer (fun he => hx (by simpa using h.in_box.mp he.2.2))

theorem Covers.inner (h : Covers T w) (ha : -(T.r:ℝ) ≤ a) (hb : b ≤ T.r)
    (hc : b ≤ -T.gate ∨ T.gate ≤ a) (hm : ⌊a⌋ ≤ m) (hn : m < ⌈b⌉)
    (hx : NearZero T.r T.D x) : placed w i j Y U (m,x) = pick j Y (m,x) :=
  retain_inner (h.near hm hn ha hb hx) (h.no_hole hm hn hc)

theorem Covers.restore (h : Covers T w) (ha : b ≤ -T.gate ∨ T.gate ≤ a) :
    read (placed w i j Y U) a b = read (assignment w.box i j Y) a b := by
  funext B
  apply local_read
  intro m hm hn x _
  apply assignment_same (R := w.holeᶜ) _ w.box i j (h.no_hole hm hn ha)
  exact ⟨fill_eqOn_compl _ _ _,fill_eqOn_compl _ _ _⟩

theorem Covers.restore_outcome {ι : Type} {d : Data ι T.r D δ} {t : ℝ}
    (h : Covers T w) (ha : b ≤ -T.gate ∨ T.gate ≤ a) (U : Pair)
    (ho : Outcome d T.S a b t H e (assignment w.box i j Y) (assignment w.box i j Z)) :
    Outcome d T.S a b t H e (placed w i j Y U) (placed w i j Z U) := by
  constructor
  · intro k
    rw [h.restore ha]
    exact ho.crossing k
  · intro x p hp
    rw [h.restore ha] at hp
    rcases ho.trace hp with hx|⟨u,hu,v,hv,h₁,h₂,h₃,k,l,q,g,r,he,hp',he',hg,he'',hr,hh⟩
    · exact .inl (by rw [h.restore ha]; exact hx)
    · refine .inr ⟨u,hu,v,hv,h₁,h₂,h₃,k,l,q,g,r,he,?_,he',?_,he'',?_,hh⟩
      · rw [h.restore (ha.imp (fun h => h₂.trans (h₃.trans h)) id)]
        exact hp'
      · rw [h.restore (ha.imp (fun h => h₃.trans h) (fun h => h.trans h₁))]
        exact hg
      · rw [h.restore (ha.imp id (fun h => (h.trans h₁).trans h₂))]
        exact hr

end
end KPZ.Matching
