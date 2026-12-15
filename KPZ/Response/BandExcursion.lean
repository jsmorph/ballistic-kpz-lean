module

public import KPZ.Response.BoxVisits

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open Band

variable {S : Set ℝ} {y z : Input} {x c : ℤ} {u v a b L : ℝ} {w : List Move} {t : ℝ≥0}

def Bound (S : Set ℝ) (y : Input) (u v : ℝ) (D : Box) (L : ℝ) :=
  ∀ a ∈ S, ∀ b ∈ S, u ≤ a → a ≤ b → b ≤ v →
    ∀ x ∈ D, ∀ w, Segment (read y a b) x w → endpoint x w ∈ D → earned a b w ≤ L

structure Control (S : Set ℝ) (y z : Input) (t : ℝ≥0) (c : ℤ) (u v L : ℝ) : Prop where
  edit : Edit S u v (Band.inner t c) y z
  large : 1 ≤ Band.radius t
  pos : 0 < L
  cap : Bound S y u v (outer t c) L
  margin : Margin S (outer t c) u v (spatialWidth t) L z

theorem Control.inside_bound (h : Control S y z t c u v L)
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ≤ a) (hab : a ≤ b) (hv : b ≤ v)
    (hp : Segment (read z a b) x w) (hi : inside (outer t c) x w) :
    earned a b w ≤ L ∧ (spatialWidth t ≤ travel w → earned a b w ≤ -4*L) :=
  h.margin a ha b hb hu hab hv x hi.start _ (Finset.Subset.refl _) w
    (hp.at_box (h.edit.new.reg.consistent _ _) hi)

/-- Each excursion pays for its outward displacement before exit.
From the boundary to the next entry of the core, all decisions are old. -/
theorem Control.excursion (h : Control S y z t c u v L)
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ≤ a) (hab : a ≤ b) (hv : b ≤ v)
    (hx : x ∈ core t c) (hp : Segment (read z a b) x w) (he : endpoint x w ∈ core t c) :
    earned a b w ≤ L ∧ (0 ≤ earned a b w → inside (outer t c) x w) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w x a
  rename_i n ih
  by_cases hi : inside (outer t c) x w
  · exact ⟨(h.inside_bound ha hb hu hab hv hp hi).1,fun _ => hi⟩
  obtain ⟨p,q,rfl,hp',hd⟩ := exit (core_outer h.large c hx) hi
  obtain ⟨r,s,rfl,hr,_⟩ := last (Hits.start hx : Hits (core t c) x p)
  rw [endpoint_append] at hd
  obtain ⟨hs,hs',hd'⟩ := far h.large hr hd
  rw [endpoint_append] at he
  obtain ⟨f,g,rfl,hf,hn⟩ := first (Hits.finish he)
  rw [← endpoint_append] at hd'
  have h₀ : Avoids (Band.inner t c) (endpoint x (r++s)) f :=
    hn.resolve_left (fun hh => hd' (by simpa [hh,endpoint] using hf))
  obtain ⟨p,h₁,h₂,h₃,h₄,h₅⟩ := h.edit.new.cut ha hb hab hp
  obtain ⟨d,h₆,h₇,h₈,h₉,h₁₀⟩ := h.edit.new.cut ha h₁ h₂ h₄
  obtain ⟨k,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩ := h.edit.new.cut h₁ hb h₃ h₅
  have h₁₆ := (h.inside_bound ha h₆ hu h₇ (h₈.trans (h₃.trans hv)) h₉ hp'.append.1).1
  have h₁₇ := (h.inside_bound h₆ h₁ (hu.trans h₇) h₈ (h₃.trans hv) h₁₀ hp'.append.2).2 hs
  have h₁₈ := h.cap p h₁ k h₁₁ (hu.trans h₂) h₁₂ (h₁₃.trans hv) _ hp'.endpoint_mem f
    (h.edit.unchanged h₁₄ h₀) (core_outer h.large _ hf)
  rw [endpoint_append] at he
  have hl : g.length < n := by
    have := List.length_pos_of_ne_nil hs'
    simp only [List.length_append] at hlen
    omega
  have h₁₉ := (ih g.length hl h₁₁ ((hu.trans h₂).trans h₁₂) h₁₃ hf h₁₅ he rfl).1
  rw [earned_append a p b,earned_append a d p,earned_append p k b]
  constructor
  · linarith only [h₁₆,h₁₇,h₁₈,h₁₉,h.pos]
  · intro he'
    exfalso
    linarith only [he',h₁₆,h₁₇,h₁₈,h₁₉,h.pos]

end Coarse

end Coordinates

end Response

end
end KPZ
