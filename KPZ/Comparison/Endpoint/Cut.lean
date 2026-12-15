module

public import KPZ.Comparison.Endpoint.Composition

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}
  {ρ : Timeline}

structure Via (b : Bool) (a : ℝ) (T t : ℝ≥0) (x y z : ℤ) (r : ℝ) (ρ : Timeline) : Prop where
  whole : reaches b (piece b a T ρ) x z
  first : reaches b (piece b a t ρ) x y
  last : reaches b (piece b (a+t) (T-t) ρ) y z
  bound : cost b t (piece b a t ρ) x y + cost b (T-t) (piece b (a+t) (T-t) ρ) y z ≤
            cost b T (piece b a T ρ) x z + r

theorem Via.mono (h : Via b a T t x y z r ρ) (he : r ≤ E) :
    Via b a T t x y z E ρ :=
  { h with bound := h.bound.trans (add_le_add le_rfl he) }

theorem split_exists (b : Bool) (a : ℝ) (ht : t ≤ T) :
    ∀ᵐ ρ ∂process, ∀ x z, reaches b (piece b a T ρ) x z → ∃ y, Via b a T t x y z 0 ρ := by
  have he := (add_tsub_cancel_of_le ht).symm
  filter_upwards [split_time b a he] with ρ h x z hx
  obtain ⟨y,h₁,h₂,h₃⟩ := h.cut hx he
  exact ⟨y,hx,h₁,h₂,by rw [h₃,add_zero]⟩

theorem extend (b : Bool) (a : ℝ) (ht : t ≤ u) (hu : u ≤ T) :
    ∀ᵐ ρ ∂process, ∀ x y z r, Via b a T t x y z r ρ →
      ∃ w, Via b a T u x w z r ρ ∧ Via b a u t x y w r ρ := by
  have he : T-t = u-t+(T-u) := by
    rw [add_comm,tsub_add_tsub_cancel hu ht]
  have he' : a+t+(↑(u-t) : ℝ) = a+u := by rw [NNReal.coe_sub ht]; ring
  have h₁ := (add_tsub_cancel_of_le ht).symm
  have h₂ := (add_tsub_cancel_of_le hu).symm
  filter_upwards [split_time b a h₁,split_time b a h₂,split_time b (a+t) he]
    with ρ hf hg hh x y z r h
  rw [he'] at hh
  obtain ⟨w,hw,hz,hb⟩ := hh.cut h.last he
  obtain ⟨hk,hk'⟩ := hf.combine h.first hw h₁
  obtain ⟨_,hl⟩ := hg.combine hk hz h₂
  exact ⟨w,⟨h.whole,hk,hz,by linarith only [h.bound,hb,hk']⟩,
    ⟨hk,h.first,hw,by linarith only [h.bound,hb,hl]⟩⟩

theorem via_shift (b : Bool) (a : ℝ) (T t : ℝ≥0) (x y z i : ℤ) (r : ℝ) (ρ : Timeline) :
    Via b a T t x y z r (spaceMap (Equiv.addRight i) ρ) ↔
      Via b a T t (x+i) (y+i) (z+i) r ρ := by
  have he (p : ℝ) (s : ℝ≥0) :
      piece b p s (spaceMap (Equiv.addRight i) ρ) = fromSiteAt i (piece b p s ρ) := by
    cases b <;> rfl
  constructor <;> rintro ⟨h₀,h₁,h₂,h₃⟩ <;> constructor <;>
    simp only [he,reaches_shift,cost_shift] at * <;> assumption

end
end KPZ.Comparison.Endpoint
