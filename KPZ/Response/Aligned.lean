module

public import KPZ.Response.Truncation

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

/-- Scores agree up to d whenever either score reaches its threshold. -/
def Aligned (θ d : ℝ) (x y : WithBot ℝ) : Prop :=
  (↑θ ≤ x ∨ ↑(θ+d) ≤ y) → y = x + ↑d

namespace Aligned

variable {θ d θ' d' a b : ℝ} {x y u v : WithBot ℝ}

theorem symm (h : Aligned θ d x y) : Aligned (θ+d) (-d) y x := by
  intro h'
  rw [add_neg_cancel_right] at h'
  rw [h h'.symm,add_assoc,← WithBot.coe_add,add_neg_cancel,WithBot.coe_zero,add_zero]

theorem transfer (h : Aligned θ d x y) (hx : ↑θ ≤ x) : ↑(θ+d) ≤ y := by
  rw [h (Or.inl hx),WithBot.coe_add]
  exact add_le_add_left hx _

theorem of_lower (h : ↑θ ≤ x → x + ↑d ≤ y) (g : ↑(θ+d) ≤ y → y + ↑(-d) ≤ x) :
    Aligned θ d x y := by
  have h₀ (hy : ↑(θ+d) ≤ y) : y ≤ x + ↑d := by
    have hh := add_le_add_left (g hy) (↑d : WithBot ℝ)
    rwa [add_assoc,← WithBot.coe_add,neg_add_cancel,WithBot.coe_zero,add_zero] at hh
  intro he
  rcases he with hx|hy
  · have hy := (add_le_add_left hx _).trans (h hx)
    rw [← WithBot.coe_add] at hy
    exact le_antisymm (h₀ hy) (h hx)
  · have hx := hy.trans (h₀ hy)
    rw [WithBot.coe_add,WithBot.add_le_add_iff_right WithBot.coe_ne_bot] at hx
    exact le_antisymm (h₀ hy) (h hx)

theorem raise (h : Aligned θ d x y) (hθ : θ ≤ θ') : Aligned θ' d x y := by
  intro he
  apply h
  exact he.imp (fun hx => (WithBot.coe_le_coe.mpr hθ).trans hx)
    (fun hy => (WithBot.coe_le_coe.mpr (add_le_add_left hθ _)).trans hy)

theorem shift (h : Aligned θ d x y) (hθ : θ + a ≤ θ') (hd : d+b = a+d') :
    Aligned θ' d' (x+↑a) (y+↑b) := by
  intro he
  have h₁ : ↑θ ≤ x ∨ ↑(θ+d) ≤ y := by
    rcases he with hx|hy
    · left
      have hh := (WithBot.coe_le_coe.mpr hθ).trans hx
      rwa [WithBot.coe_add,WithBot.add_le_add_iff_right WithBot.coe_ne_bot] at hh
    · right
      have hh := (WithBot.coe_le_coe.mpr (by linarith : θ+d+b ≤ θ'+d')).trans hy
      rwa [WithBot.coe_add,WithBot.add_le_add_iff_right WithBot.coe_ne_bot] at hh
  rw [h h₁,add_assoc,add_assoc,← WithBot.coe_add,← WithBot.coe_add,hd]

theorem le (h : Aligned θ d x y) (g : Aligned θ d u v)
    (hx : ↑θ ≤ x) (hu : u ≤ x) : v ≤ y := by
  by_contra! h'
  have hv := (h.transfer hx).trans h'.le
  rw [g (Or.inr hv),h (Or.inl hx),WithBot.add_lt_add_iff_right WithBot.coe_ne_bot] at h'
  exact h'.not_ge hu

theorem lt (h : Aligned θ d x y) (g : Aligned θ d u v)
    (hx : ↑θ ≤ x) (hu : u < x) : v < y := by
  by_contra! h'
  have hv := (h.transfer hx).trans h'
  rw [g (Or.inr hv),h (Or.inl hx),WithBot.add_le_add_iff_right WithBot.coe_ne_bot] at h'
  exact hu.not_ge h'

theorem compare (h : Aligned θ d x y) (g : Aligned θ d u v)
    (hx : ↑θ ≤ x) (hu : ↑θ ≤ u) : y < v ↔ x < u := by
  rw [h (Or.inl hx),g (Or.inl hu),WithBot.add_lt_add_iff_right WithBot.coe_ne_bot]

end Aligned

end Response

end
end KPZ
