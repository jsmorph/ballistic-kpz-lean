module

public import KPZ.Response.PricedData

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

variable {e f : Experiment κ} {p q : Slices} {z y j t : ℤ} {L b b' θ d : ℝ}

theorem Seam.left_score (h : e.Seam z b p.1) : (e.offer b z p.1).left = ↑(e.u z p.1) :=
  (Offer.lower_value h.lower).symm.trans h.left_eq

theorem Seam.right_score (h : e.Seam z b p.1) :
    (e.offer b (z+1) p.1).right = ↑(e.v z b p.1) :=
  (Offer.upper_value h.upper).symm.trans h.right_eq

namespace PricedData

theorem extra (h : e.PricedData f p q z t L b b' θ d) (hy : y = z ∨ y = z+1)
    (hs : e.Seam z b p.1) (he : θ ≤ e.extra z y b p) :
    f.Seam (z+t) b' q.1 ∧ f.extra (z+t) (y+t) b' q = e.extra z y b p + d := by
  let w := e.vacancy z y b p.1
  have hw : z-1 ≤ w ∧ w ≤ z+1 := by unfold w Experiment.vacancy; split <;> omega
  have ha := h.vacancy (x := z) (Or.inl rfl) hw
  have hb := h.vacancy (x := z+1) (Or.inr rfl) hw
  rw [show z+1+t = z+t+1 by ring] at hb
  have hu : ↑θ ≤ (e.offer b z p.1).left + ↑(flatLevel w p.2) := by
    rw [hs.left_score,← WithBot.coe_add,WithBot.coe_le_coe]
    exact he.trans (add_le_add_left (min_le_left _ _) _)
  have hv : ↑θ ≤ (e.offer b (z+1) p.1).right + ↑(flatLevel w p.2) := by
    rw [hs.right_score,← WithBot.coe_add,WithBot.coe_le_coe]
    exact he.trans (add_le_add_left (min_le_right _ _) _)
  have hs' : f.Seam (z+t) b' q.1 := ⟨ha.strict hu hs.1,hb.upper hv hs.2⟩
  have h₁ := ha.left (Or.inl hu)
  have h₂ := hb.right (Or.inl hv)
  rw [hs'.left_score,hs.left_score,← WithBot.coe_add,← WithBot.coe_add,
    ← WithBot.coe_add,WithBot.coe_eq_coe] at h₁
  rw [hs'.right_score,hs.right_score,← WithBot.coe_add,← WithBot.coe_add,
    ← WithBot.coe_add,WithBot.coe_eq_coe] at h₂
  have hcomp : f.u (z+t) q.1 < f.v (z+t) b' q.1 ↔ e.u z p.1 < e.v z b p.1 := by
    constructor <;> intro hlt <;> linarith only [h₁,h₂,hlt]
  have hw' : f.vacancy (z+t) (y+t) b' q.1 = w+t := by
    unfold w Experiment.vacancy
    rw [if_congr hcomp rfl rfl]
    split <;> ring
  refine ⟨hs',?_⟩
  rw [Experiment.extra,hw',← min_add_add_right,h₁,h₂,min_add_add_right,min_add_add_right]
  rfl

private theorem cap_le (h : e.PricedData f p q z t L b b' θ d)
    (hj : j = z ∨ j = z+1) (hy : y = z ∨ y = z+1) :
    e.capped L z j y b p ≤ f.capped L (z+t) (j+t) (y+t) b' q := by
  by_cases hx : 0 < e.capped L z j y b p
  swap
  · exact (not_lt.mp hx).trans (f.capped_nonneg h.nonneg _ _ _ _ _)
  have hs : |b - e.freeGap p| ≤ L ∧ e.Seam z b p.1 := by
    by_contra hn
    simp [capped,hn] at hx
  have he : θ ≤ e.extra z y b p := by
    by_contra! hlt
    rw [capped,ite_eq_left hs,h.floor] at hx
    have hneg := sub_nonpos.mpr (hlt.le.trans (le_max_right (e.G b (after j p)) θ))
    exact hx.not_ge ((min_le_right _ _).trans (max_le hneg le_rfl))
  obtain ⟨hs',he'⟩ := h.extra hy hs.2 he
  have hb' : |b' - f.freeGap q| ≤ L := by rw [h.price_eq]; exact hs.1
  rw [capped,ite_eq_left hs,capped,ite_eq_left ⟨hb',hs'⟩,h.floor,h.floor_eq,
    he',h.G_eq hj,add_sub_add_right_eq_sub]

theorem cap_eq (h : e.PricedData f p q z t L b b' θ d)
    (hj : j = z ∨ j = z+1) (hy : y = z ∨ y = z+1) :
    e.capped L z j y b p = f.capped L (z+t) (j+t) (y+t) b' q := by
  refine le_antisymm (h.cap_le hj hy) ?_
  simpa only [add_neg_cancel_right] using
    h.symm.cap_le (j := j+t) (y := y+t) (by omega) (by omega)

theorem density_eq (h : e.PricedData f p q z t L b b' θ d) :
    e.truncatedDensity L z b p = f.truncatedDensity L (z+t) b' q := by
  rw [truncatedDensity,truncatedDensity,h.cap_eq (Or.inl rfl) (Or.inr rfl),
    h.cap_eq (Or.inr rfl) (Or.inl rfl),show z+1+t = z+t+1 by ring]

end PricedData

theorem OptionData.truncatedX_eq (h : e.OptionData f p q z t L)
    (hp : Marked p) (hq : Marked q) (hL : 0 ≤ L) :
    e.truncatedX L z p = f.truncatedX L (z+t) q := by
  calc
    _ = ∫ b, f.truncatedDensity L (z+t) (b + (f.freeGap q - e.freeGap p)) q :=
      integral_congr_ae (ae_of_all _ fun b => (h.priced hp hq hL b).density_eq)
    _ = _ := integral_add_right_eq_self (fun b => f.truncatedDensity L (z+t) b q) _

end Experiment

end Response

end
end KPZ
