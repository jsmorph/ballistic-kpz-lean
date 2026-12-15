module

public import KPZ.Response.OptionData

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

/-- Both labels have the same score offsets at a given continuation. -/
structure OfferMatch (θ d : ℝ) (u v : Offer) (a b : ℝ) : Prop where
  left : Aligned θ d (u.left + ↑a) (v.left + ↑b)
  right : Aligned θ d (u.right + ↑a) (v.right + ↑b)

namespace OfferMatch

variable {u v : Offer} {θ d a b : ℝ} {x t : ℤ} {H K : ℤ → ℝ}

theorem lower (h : OfferMatch θ d u v a b) (hu : ↑θ ≤ u.left + ↑a)
    (hl : u.Lower) : v.Lower :=
  (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp
    (h.left.le h.right hu (add_le_add_left hl _))

theorem strict (h : OfferMatch θ d u v a b) (hu : ↑θ ≤ u.left + ↑a)
    (hl : u.right < u.left) : v.right < v.left :=
  (WithBot.add_lt_add_iff_right WithBot.coe_ne_bot).mp
    (h.left.lt h.right hu (WithBot.add_lt_add_right WithBot.coe_ne_bot hl))

theorem upper (h : OfferMatch θ d u v a b) (hu : ↑θ ≤ u.right + ↑a)
    (hl : u.left < u.right) : v.left < v.right :=
  (WithBot.add_lt_add_iff_right WithBot.coe_ne_bot).mp
    (h.right.lt h.left hu (WithBot.add_lt_add_right WithBot.coe_ne_bot hl))

theorem payoff (h : ∀ w, w = x ∨ w = x-1 → OfferMatch θ d u v (H w) (K (w+t)))
    (hu : ↑θ ≤ u.payoff x H) : v.payoff (x+t) K = u.payoff x H + ↑d := by
  by_cases hl : u.Lower
  · rw [Offer.payoff_lower hl] at hu ⊢
    have hw := h (x-1) (Or.inr rfl)
    rw [Offer.payoff_lower (hw.lower hu hl),show x+t-1 = x-1+t by ring]
    exact hw.left (Or.inl hu)
  · rw [Offer.payoff_upper hl] at hu ⊢
    have hw := h x (Or.inl rfl)
    rw [Offer.payoff_upper (hw.upper hu (lt_of_not_ge hl)).not_ge]
    exact hw.right (Or.inl hu)

end OfferMatch

end Response

end
end KPZ
