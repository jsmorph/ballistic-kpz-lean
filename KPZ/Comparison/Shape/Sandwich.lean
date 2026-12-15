module

public import KPZ.Comparison.Shape.Between

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {N l m : ℕ} {n : ℝ≥0} {a d e u : ℝ}
  {S : Set ℝ} {f g : ℝ} {o : ℤ}

theorem OnGrid.pair (h : OnGrid q ε M C p n r ρ) (hl : tick l ≤ n)
    (hj : |atGrid l j| ≤ 2*n) (hk : j < k) (hk' : ((k-j:ℤ):ℝ) ≤ M) (i o : ℤ) :
    Raw false i (maxSpeed*duration (atGrid l j) (atGrid l k) + C*weight n (tick l) i r)
      (ρ (atGrid l j,atGrid l k)) ∧
    Estimate q ε (duration (atGrid l j) (atGrid l k)) (C*weight n (tick l) i r)
      (C*errorScale n (tick l) i r p) i o (ρ (atGrid l j,atGrid l k)) := by
  have hm : 1 ≤ k-j := by omega
  have hh := h l j (k-j) hl hj hm hk' i
  have hd := grid_duration hm l j
  rw [add_sub_cancel] at hh hd
  rw [hd,errorScale,← mul_assoc C]
  exact ⟨hh.1,hh.2 o⟩

theorem Frame.between (hf : Frame n M a d l j k) (hM : 4 ≤ M)
    (ha : a ∈ S) (hd : d ∈ S) (had : a < d) (hc : Coherent (withGrid S) ρ)
    (h : OnGrid v η (2*M+2) C p n r ρ)
    (hi : Wait (withGrid S) ρ i (atGrid l j) (atGrid l (j+1)) A)
    (ho : Wait (withGrid S) ρ o (atGrid l k) (atGrid l (k+1)) H)
    (hL : C*weight n (tick l) i r ≤ L) (hE : C*errorScale n (tick l) i r p+A+H ≤ E) :
    Between v η M L E a d (tick l) i o ρ := by
  have ha' : a ∈ withGrid S := sub_grid ha
  have hd' : d ∈ withGrid S := sub_grid hd
  obtain ⟨h₁,h₂⟩ := hi a ha' hf.left hf.left'.le
  obtain ⟨h₃,h₄⟩ := ho d hd' hf.right hf.right'.le
  constructor
  · rcases hf.below with h₅|⟨h₅,h₆⟩
    · exact .inl h₅
    exact .inr ⟨by rw [h₅,tick_zero,NNReal.coe_one],h₆⟩
  · intro hx
    have h₅ := hf.left.trans (had.le.trans hf.right'.le)
    obtain ⟨hr,hp⟩ := hc.extend (mem_grid _ _) ha' hd' (mem_grid _ _) hf.left had.le hf.right'.le hx
    obtain ⟨h₆,h₇⟩ := h.pair hf.size hf.first_abs
      (show j < k+1 by have := hf.order; omega) hf.outer_width i o
    have hv := h₆.travel hr
    have he := h₇.lower hr
    rw [span h₅] at he hv
    refine ⟨_,hf.outer_times.1,hf.outer_times.2,?_,hv.trans (add_le_add le_rfl hL)⟩
    change (1-η)*_ ≤ passage (atGrid l j) (atGrid l (k+1)) i o ρ + _ at he
    linarith only [he,hE,hp,h₁,h₄]
  · intro hs
    have h₅ := hf.inner_order hM hs
    have h₆ := (grid_mono l h₅).le
    have h₇ : ((k-(j+1):ℤ):ℝ) ≤ 2*M+2 :=
      le_trans (Int.cast_le.mpr (by omega : k-(j+1) ≤ k+1-j)) hf.outer_width
    have he := (h.pair hf.size hf.second_abs h₅ h₇ i o).2
    refine ⟨_,hf.inner_times.1,hf.inner_times.2,?_⟩
    intro hz hu
    rw [← span h₆] at hz hu
    have ht := he.truePath hz (hL.trans hu)
    obtain ⟨hr,hp⟩ := hc.extend ha' (mem_grid _ _) (mem_grid _ _) hd' hf.left'.le h₆ hf.right ht
    have h₈ := he.upper hz
    rw [span h₆] at h₈
    change passage (atGrid l (j+1)) (atGrid l k) i o ρ ≤ _ at h₈
    exact ⟨hr,by linarith only [h₈,hp,h₂,h₃,hE]⟩

end
end KPZ.Comparison.Shape
