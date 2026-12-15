module

public import KPZ.Comparison.Endpoint.Basic

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}

def piece (b : Bool) (a : ℝ) (t : ℝ≥0) (ρ : Timeline) : Slice :=
  if b then ρ (-(a+t),-a) else ρ (a,a+t)

theorem piece_law (b : Bool) (a : ℝ) (t : ℝ≥0) :
    MeasurePreserving (piece b a t) process (clocks t) := by
  cases b
  · simpa only [duration,add_sub_cancel_left,Real.toNNReal_coe] using! clock_law a (a+t)
  · simpa only [duration,show -a - -(a+t) = (t:ℝ) by ring,Real.toNNReal_coe]
      using! clock_law (-(a+t)) (-a)

structure Pasting (b : Bool) (ω η ξ : Slice) : Prop where
  append : ∀ {x y z : ℤ} {k l : ℕ}, scoreAt b ω x y = ↑k → scoreAt b η y z = ↑l →
    ∃ n : ℕ, scoreAt b ξ x z = ↑n ∧ k+l ≤ n
  split : ∀ {x z : ℤ} {m : ℕ}, scoreAt b ξ x z = ↑m →
    ∃ y : ℤ, ∃ k l : ℕ, scoreAt b ω x y = ↑k ∧ scoreAt b η y z = ↑l ∧ m = k+l

theorem Pasting.flip (h : Pasting b ω η ξ) : Pasting (!b) η ω ξ where
  append h₁ h₂ := by
    simp only [scoreAt_not] at h₁ h₂ ⊢
    rw [Nat.add_comm]
    exact h.append h₂ h₁
  split h₁ := by
    simp only [scoreAt_not] at h₁ ⊢
    obtain ⟨y,k,l,hk,hl,he⟩ := h.split h₁
    exact ⟨y,l,k,hl,hk,he.trans (Nat.add_comm _ _)⟩

theorem Pasting.combine (h : Pasting b ω η ξ) (hx : reaches b ω x y)
    (hy : reaches b η y z) (he : T = t+u) :
    reaches b ξ x z ∧ cost b T ξ x z ≤ cost b t ω x y + cost b u η y z := by
  obtain ⟨k,hk⟩ := hx.exists
  obtain ⟨l,hl⟩ := hy.exists
  obtain ⟨m,hm,h₁⟩ := h.append hk hl
  refine ⟨by simp [reaches,hm],?_⟩
  rw [cost_eq hk,cost_eq hl,cost_eq hm,he,NNReal.coe_add]
  linarith only [show (k:ℝ)+l ≤ m by exact_mod_cast h₁]

theorem Pasting.cut (h : Pasting b ω η ξ) (hx : reaches b ξ x z) (he : T = t+u) :
    ∃ y, reaches b ω x y ∧ reaches b η y z ∧
      cost b T ξ x z = cost b t ω x y + cost b u η y z := by
  obtain ⟨m,hm⟩ := hx.exists
  obtain ⟨y,k,l,hk,hl,h₁⟩ := h.split hm
  refine ⟨y,by simp [reaches,hk],by simp [reaches,hl],?_⟩
  rw [cost_eq hk,cost_eq hl,cost_eq hm,he,NNReal.coe_add,h₁,Nat.cast_add]
  ring

theorem pasting {d e : ℝ} (ha : a ≤ d) (hb : d ≤ e) :
    ∀ᵐ ρ ∂process, Pasting false (ρ (a,d)) (ρ (d,e)) (ρ (a,e)) := by
  have h (a d : ℝ) := (clock_law a d).quasiMeasurePreserving.ae
    ((clocks_consistent (duration a d)).and (finite_depth _))
  filter_upwards [h a d,h d e,h a e,concat ha hb] with ρ h₁ h₂ h₃ he
  rw [he] at h₃ ⊢
  exact ⟨fun f g => passage_join h₁.1 h₂.1 (h₃.2 _) f g,
    fun f => passage_split h₁.2 h₂.2 h₁.1 h₂.1 (h₃.2 _) f⟩

theorem split_time (b : Bool) (a : ℝ) (he : T = t+u) :
    ∀ᵐ ρ ∂process, Pasting b (piece b a t ρ) (piece b (a+t) u ρ) (piece b a T ρ) := by
  subst T
  cases b
  · simp only [piece,Bool.false_eq_true,↓reduceIte,NNReal.coe_add,← add_assoc]
    exact pasting (by linarith [t.coe_nonneg]) (by linarith [u.coe_nonneg])
  · simp only [piece,↓reduceIte,NNReal.coe_add,← add_assoc]
    filter_upwards [pasting (a := -(a+t+u)) (d := -(a+t)) (e := -a)
      (by linarith [u.coe_nonneg]) (by linarith [t.coe_nonneg])] with ρ h
    exact h.flip

end
end KPZ.Comparison.Endpoint
