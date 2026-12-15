module

public import KPZ.Response.Options

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Intervals

namespace Prizes

variable {J K : Prizes} {p q : Slices} {x y w j z t : ℤ} {θ d : ℝ}

private theorem OptionMatch.after_le (h : J.OptionMatch K p q z t θ d)
    (hp : Marked p) (hq : Marked q) (hj : j = z ∨ j = z+1) (hw : w = y ∨ w = y-1)
    (hy : ↑θ ≤ J.arrive y (after j p).1 + ↑(flatLevel w p.2)) :
    J.arrive y (after j p).1 + ↑(flatLevel w p.2) + ↑d ≤
      K.arrive (y+t) (after (j+t) q).1 + ↑(flatLevel (w+t) q.2) := by
  have hr := (WithBot.add_ne_bot.mp ((WithBot.bot_lt_coe _).trans_le hy).ne').1
  obtain ⟨x,k,hk,hx⟩ := arrive_predecessor hp hr
  have ha := h _ _ _ (Allowed.ring hj hk hw)
  have he : J.arrive y (after j p).1 + ↑(flatLevel w p.2) = J.optionScore x w k p := by
    rw [hx,add_assoc,← WithBot.coe_add,optionScore]
  rw [he,← ha (Or.inl (hy.trans_eq he)),optionScore,WithBot.coe_add,← add_assoc]
  exact add_le_add_left (K.arrive_step hq (hk.translate t)) _

theorem OptionMatch.after_shift (h : J.OptionMatch K p q z t θ d)
    (hp : Marked p) (hq : Marked q) (hj : j = z ∨ j = z+1) (hw : w = y ∨ w = y-1) :
    Aligned θ d (J.arrive y (after j p).1 + ↑(flatLevel w p.2))
      (K.arrive (y+t) (after (j+t) q).1 + ↑(flatLevel (w+t) q.2)) := by
  refine Aligned.of_lower (h.after_le hp hq hj hw) ?_
  intro hy
  simpa only [add_neg_cancel_right] using
    h.symm.after_le hq hp (j := j+t) (by omega) (y := y+t) (w := w+t) (by omega) hy

theorem OptionMatch.after (h : J.OptionMatch K p q z t θ d)
    (hp : Marked p) (hq : Marked q) (hj : j = z ∨ j = z+1) (y : ℤ) :
    Aligned θ d (J.through y (Marks.after j p)) (K.through (y+t) (Marks.after (j+t) q)) :=
  h.after_shift hp hq hj (Or.inl rfl)

private theorem OptionMatch.before_le (h : J.OptionMatch K p q z t θ d)
    (hp : Marked p) (hq : Marked q) (hj : j = z ∨ j = z+1)
    (hx : ↑θ ≤ J.through x (before j p)) :
    J.through x (before j p) + ↑d ≤ K.through (x+t) (before (j+t) q) := by
  obtain ⟨y,⟨k,hk,he⟩,_⟩ := lastLink_exists hp j x
  have hu : J.through x (before j p) = J.optionScore x y k p := by
    simp only [through,optionScore,flatLevel,he,Nat.cast_add]
    rfl
  have ha := h _ _ _ (Allowed.ring hj hk (Or.inl rfl))
  rw [hu,← ha (Or.inl (hx.trans_eq hu))]
  exact add_le_add_right (WithBot.coe_le_coe.mpr ((hk.translate t).continue_le hq)) _

theorem OptionMatch.before (h : J.OptionMatch K p q z t θ d)
    (hp : Marked p) (hq : Marked q) (hj : j = z ∨ j = z+1) (x : ℤ) :
    Aligned θ d (J.through x (Marks.before j p)) (K.through (x+t) (Marks.before (j+t) q)) := by
  refine Aligned.of_lower (h.before_le hp hq hj) ?_
  intro hx
  simpa only [add_neg_cancel_right] using
    h.symm.before_le hq hp (j := j+t) (x := x+t) (by omega) hx

end Prizes

end Response

end
end KPZ
