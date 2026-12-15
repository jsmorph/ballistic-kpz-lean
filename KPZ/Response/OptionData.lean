module

public import KPZ.Response.OptionWinner

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

open Intervals

/-- Classwise agreement for options with slack at most 5L. -/
structure OptionData (e f : Experiment κ) (p q : Slices) (z t : ℤ) (L : ℝ) : Prop where
  left : e.A.OptionMatch f.A p q z t (e.A.free (join p) - 5*L)
    (f.A.free (join q) - e.A.free (join p))
  right : e.B.OptionMatch f.B p q z t (e.B.free (join p) - 5*L)
    (f.B.free (join q) - e.B.free (join p))

variable {e f : Experiment κ} {p q : Slices} {j z t : ℤ} {L : ℝ}

theorem OptionData.symm (h : e.OptionData f p q z t L) :
    f.OptionData e q p (z+t) (-t) L := by
  have he (a b : ℝ) : a-5*L+(b-a) = b-5*L := by ring
  exact ⟨by simpa only [he,neg_sub] using h.left.symm,
    by simpa only [he,neg_sub] using h.right.symm⟩

theorem OptionData.merge (h : e.OptionData f p q z t L)
    (hp : Marked p) (hq : Marked q) (hL : 0 ≤ L) (hj : j = z ∨ j = z+1) :
    e.MergeAt j z p ↔ f.MergeAt (j+t) (z+t) q := by
  have ha := h.left.last_before hp hq (by linarith) hj z
  have hb := h.right.last_before hp hq (by linarith) hj (z+1)
  have ha' := h.left.last_after hp hq (by linarith) hj
  have hb' := h.right.last_after hp hq (by linarith) hj
  rw [show z+1+t = z+t+1 by ring] at hb
  rw [MergeAt,MergeAt,ha,hb]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨x,hx,hx'⟩
    exact ⟨x+t,(ha' x).mp hx,(hb' x).mp hx'⟩
  · rintro ⟨x,hx,hx'⟩
    exact ⟨x-t,(ha' _).mpr (by rwa [sub_add_cancel]),(hb' _).mpr (by rwa [sub_add_cancel])⟩

theorem OptionData.mergerTerm_eq (h : e.OptionData f p q z t L)
    (hp : Marked p) (hq : Marked q) (hL : 0 ≤ L) (hj : j = z ∨ j = z+1) :
    e.mergerTerm j z p = f.mergerTerm (j+t) (z+t) q := by
  by_cases he : e.MergeAt j z p
  · simp [mergerTerm,he,(h.merge hp hq hL hj).mp he]
  · simp [mergerTerm,he,mt (h.merge hp hq hL hj).mpr he]

theorem OptionData.Y_eq (h : e.OptionData f p q z t L)
    (hp : Marked p) (hq : Marked q) (hL : 0 ≤ L) : e.Y z p = f.Y (z+t) q := by
  rw [Y,Y,h.mergerTerm_eq hp hq hL (Or.inl rfl),h.mergerTerm_eq hp hq hL (Or.inr rfl),
    show z+1+t = z+t+1 by ring]

end Experiment

end Response

end
end KPZ
