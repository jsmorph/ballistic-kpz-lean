module

public import KPZ.Barrier.Panels

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields

structure Parameters (Z : Zone) (m L : ℕ) (E c : ℝ) : Prop where
  regular : 10 ≤ m
  length : 1 ≤ L
  radius : 100*(m:ℝ) ≤ Z.radius
  cheap : c ≤ 1
  price : 0 < c
  valid : 0 ≤ E
  error : E ≤ 10000*(m:ℝ)
  budget : L*(E+40) ≤ 1000*(m:ℝ)^2

variable {n i j m L : ℕ} {ω : Sample n} {Z : Zone} {x y l u : ℤ}
  {P : Track} {E c : ℝ}

theorem Parameters.large (h : Parameters Z m L E c) : 10 ≤ (m : ℝ) := by
  exact_mod_cast h.regular

theorem Panels.departure (h : Panels Z m L E c ω) (a : Parameters Z m L E c) :
    Local Z ω := h.localize (by have := a.regular; omega) a.length a.radius

theorem Panels.estimates (h : Panels Z m L E c ω) (a : Parameters Z m L E c)
    (hij : i ≤ j) (hj : j ≤ n) (hL : j ≤ i+L)
    (hu : ∀ x ∈ Z.domain, ∀ y ∈ Z.domain, 10000*(m:ℝ) ≤ span i j →
      dist x y ≤ span i j/2 →
      Connect Z ω i j x y (shapeCost (j-i:ℕ) x y + 10000*m)) :
    Estimates Z ω i j (10000*m) (c/100) := by
  have hm := a.large
  have h₀ : 0 ≤ span i j := by rw [span_eq hij]; exact NNReal.coe_nonneg _
  have far : ∀ P, Walk Z ω i j P → (m:ℝ) ≤ span i j →
      span i j/4 < dist (P.site i) (P.site j) →
      4*c*span i j ≤ charge P i j := by
    intro P hp ht hd
    rw [span_eq hij] at ht hd ⊢
    exact ((h.good i j hij hj hL _ (hp.1 i le_rfl hij)).far ht _ hd).trans
      (h.walk hp hij hj hL).1
  have near : ∀ P, Walk Z ω i j P → (m:ℝ) ≤ span i j →
      dist (P.site i) (P.site j) ≤ span i j/2 →
      0 ≤ shapeCost (j-i:ℕ) (P.site i) (P.site j) ∧
      shapeCost (j-i:ℕ) (P.site i) (P.site j) - 10000*m ≤ charge P i j := by
    intro P hp ht hd
    have hh : dist (P.site i) (P.site j) ≤ 0.9*span i j := by linarith
    have ht' : 0 < span i j := by linarith
    rw [span_eq hij] at ht hd ht' hh
    refine ⟨shapeCost_nonneg ?_,?_⟩
    · rw [abs_div,abs_of_pos ht',div_le_iff₀ ht',one_mul]
      unfold dist at hd
      linarith
    have hq := (h.good i j hij hj hL _ (hp.1 i le_rfl hij)).accurate ht _ hh
    linarith only [(abs_le.mp (AccuratePair.iff.mp hq).2).1,
      (h.walk hp hij hj hL).1,a.error]
  refine ⟨?_,?_,?_,?_,hu⟩
  · intro P hp
    rcases lt_or_ge (span i j) m with ht|ht
    · linarith only [ht,(h.walk hp hij hj hL).2.2,hm]
    rcases lt_or_ge (span i j/4) (dist (P.site i) (P.site j)) with hd|hd
    · linarith only [far _ hp ht hd,mul_nonneg a.price.le h₀,hm]
    obtain ⟨hh,hc⟩ := near _ hp ht (by linarith)
    linarith
  · intro P hp ht
    linarith only [(h.walk hp hij hj hL).2.1,hm,ht,
      mul_le_of_le_one_left (dist_nonneg (P.site i) (P.site j)) a.cheap]
  · intro P hp ht hd
    have ht' : (m:ℝ) ≤ span i j := by linarith
    have hd' : dist (P.site i) (P.site j) ≤ 20*span i j := by
      linarith only [ht',(h.walk hp hij hj hL).2.1]
    linarith only [far _ hp ht' hd,mul_le_mul_of_nonneg_left hd' a.price.le,
      mul_nonneg a.price.le h₀]
  intro P hp ht hd
  exact (near P hp (by linarith) hd).2

end
end KPZ.Barrier
