module

public import KPZ.Response.Aligned

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Intervals

/-- At the marked cut a path can pass straight through or use an inserted
ring at z or z+1.  It can then shift down one site. -/
def Allowed (z x w : ℤ) (k : ℕ) : Prop :=
  ∃ y, (w = y ∨ w = y-1) ∧
    ((x = y ∧ k = 0) ∨ ∃ j, (j = z ∨ j = z+1) ∧ Link j x y k)

variable {z x y w j : ℤ} {k : ℕ}

theorem Allowed.straight (z x : ℤ) : Allowed z x x 0 :=
  ⟨x,Or.inl rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem Allowed.ring (hj : j = z ∨ j = z+1) (hk : Link j x y k) (hw : w = y ∨ w = y-1) :
    Allowed z x w k := ⟨y,hw,Or.inr ⟨j,hj,hk⟩⟩

theorem Allowed.vacancy (hx : x = z ∨ x = z+1) (hw : z-1 ≤ w ∧ w ≤ z+1) :
    Allowed z x w 0 := by
  by_cases h : w = x ∨ w = x-1
  · exact ⟨x,h,Or.inl ⟨rfl,rfl⟩⟩
  rcases hx with rfl|rfl
  · exact Allowed.ring (Or.inl rfl) (Link.up _) (by omega)
  · exact Allowed.ring (Or.inr rfl) (Link.down _) (by omega)

theorem Marks.Link.translate (hk : Link j x y k) (t : ℤ) : Link (j+t) (x+t) (y+t) k := by
  unfold Link at *
  omega

theorem Allowed.translate (h : Allowed z x w k) (t : ℤ) : Allowed (z+t) (x+t) (w+t) k := by
  obtain ⟨y,hw,h⟩ := h
  refine ⟨y+t,by clear h; omega,?_⟩
  rcases h with h|⟨j,hj,hk⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨j+t,by omega,hk.translate t⟩

namespace Prizes

def optionScore (J : Prizes) (x w : ℤ) (k : ℕ) (p : Slices) :=
  J.arrive x p.1 + ↑((k:ℝ)+flatLevel w p.2)

/-- Agreement for all option values at or above the two corresponding floors. -/
def OptionMatch (J K : Prizes) (p q : Slices) (z t : ℤ) (θ d : ℝ) : Prop :=
  ∀ x w k, Allowed z x w k →
    Aligned θ d (J.optionScore x w k p) (K.optionScore (x+t) (w+t) k q)

variable {J K : Prizes} {p q : Slices} {t : ℤ} {θ d : ℝ}

theorem OptionMatch.symm (h : J.OptionMatch K p q z t θ d) :
    K.OptionMatch J q p (z+t) (-t) (θ+d) (-d) := by
  intro x w k hk
  have hh := hk.translate (-t)
  rw [add_neg_cancel_right] at hh
  simpa only [add_assoc,neg_add_cancel,add_zero] using (h _ _ _ hh).symm

theorem OptionMatch.vacancy (h : J.OptionMatch K p q z t θ d)
    (hx : x = z ∨ x = z+1) (hw : z-1 ≤ w ∧ w ≤ z+1) :
    Aligned θ d (J.arrive x p.1 + ↑(flatLevel w p.2))
      (K.arrive (x+t) q.1 + ↑(flatLevel (w+t) q.2)) := by
  simpa only [optionScore,Nat.cast_zero,zero_add] using h _ _ _ (Allowed.vacancy hx hw)

end Prizes

end Response

end
end KPZ
