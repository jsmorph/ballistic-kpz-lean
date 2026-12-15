module

public import KPZ.Response.OptionRing

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Intervals

namespace Prizes

variable {J K : Prizes} {p q : Slices} {θ d : ℝ} {t j z : ℤ}

private theorem wins_congr (hp : Legal p) (hq : Legal q) (hθ : θ ≤ J.free (join p))
    (h : ∀ x, Aligned θ d (J.through x p) (K.through (x+t) q)) (x : ℤ) :
    J.Wins x p ↔ K.Wins (x+t) q := by
  obtain ⟨y,hy⟩ := J.wins_exists hp
  obtain ⟨w,hw⟩ := K.wins_exists hq
  have hc : (↑θ : WithBot ℝ) ≤ J.through y p :=
    (WithBot.coe_le_coe.mpr hθ).trans_eq hy.symm
  have hl : J.free (join p) + d ≤ K.free (join q) := by
    have hh := K.through_le_free hq (y+t)
    rwa [h y (Or.inl hc),show J.through y p = _ from hy,← WithBot.coe_add,
      WithBot.coe_le_coe] at hh
  have hθ' := (add_le_add_left hθ d).trans hl
  have hmax : K.free (join q) = J.free (join p) + d := by
    apply le_antisymm _ hl
    have hw' : K.through (w-t+t) q = ↑(K.free (join q)) := by rw [sub_add_cancel]; exact hw
    have he := h (w-t) (Or.inr ((WithBot.coe_le_coe.mpr hθ').trans_eq hw'.symm))
    rw [hw'] at he
    have hh := add_le_add_left (J.through_le_free hp (w-t)) (↑d : WithBot ℝ)
    rwa [← he,← WithBot.coe_add,WithBot.coe_le_coe] at hh
  unfold Wins
  constructor
  · intro hx
    rw [h x (Or.inl ((WithBot.coe_le_coe.mpr hθ).trans_eq hx.symm)),hx,hmax,
      WithBot.coe_add]
  · intro hx
    have he := h x (Or.inr ((WithBot.coe_le_coe.mpr hθ').trans_eq hx.symm))
    rw [hx,hmax,WithBot.coe_add,WithBot.add_right_inj WithBot.coe_ne_bot] at he
    exact he.symm

theorem last_congr (hp : Legal p) (hq : Legal q) (hθ : θ ≤ J.free (join p))
    (h : ∀ x, Aligned θ d (J.through x p) (K.through (x+t) q)) (x : ℤ) :
    J.Last x p ↔ K.Last (x+t) q := by
  have hw := wins_congr hp hq hθ h
  constructor
  · intro hx
    refine ⟨(hw x).mp hx.1,fun y hy => ?_⟩
    have := hx.2 (y-t) ((hw _).mpr (by rwa [sub_add_cancel]))
    omega
  · intro hx
    refine ⟨(hw x).mpr hx.1,fun y hy => ?_⟩
    have := hx.2 (y+t) ((hw _).mp hy)
    omega

theorem OptionMatch.last_before (h : J.OptionMatch K p q z t θ d)
    (hp : Marked p) (hq : Marked q) (hθ : θ ≤ J.free (join p))
    (hj : j = z ∨ j = z+1) (x : ℤ) :
    J.Last x (Marks.before j p) ↔ K.Last (x+t) (Marks.before (j+t) q) :=
  last_congr (hp.before j) (hq.before (j+t)) (hθ.trans (J.free_mono_ring hp j))
    (h.before hp hq hj) x

theorem OptionMatch.last_after (h : J.OptionMatch K p q z t θ d)
    (hp : Marked p) (hq : Marked q) (hθ : θ ≤ J.free (join p))
    (hj : j = z ∨ j = z+1) (x : ℤ) :
    J.Last x (Marks.after j p) ↔ K.Last (x+t) (Marks.after (j+t) q) := by
  apply last_congr (hp.after j) (hq.after (j+t)) _ (h.after hp hq hj)
  unfold Marks.after
  rw [← join_assoc]
  exact hθ.trans (J.free_mono_ring hp j)

end Prizes

end Response

end
end KPZ
