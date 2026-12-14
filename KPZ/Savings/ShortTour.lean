module

public import KPZ.Savings.Cover
public import KPZ.Savings.Clearance

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

open scoped NNReal

variable {S : Finset Point} {u v τ a : ℝ} {p : Corner} {z : Point}
  {m n R : ℕ} {i : Junction.Class R} {b : Bool} {g : ℝ → ℝ}

theorem spaced_card (h : Tour z n S)
    (hs : (S : Set Point).Pairwise (fun x y => a ≤ (step x y:ℝ)))
    {d : ℝ} (hd : 0 ≤ d) (hz : ∀ y ∈ S, a ≤ step z y+d) :
    a*S.card ≤ n+d := by
  induction h generalizing d with
  | empty =>
    rw [Finset.card_empty,Nat.cast_zero,mul_zero]
    positivity
  | @cons x y n l T h hy hl ih =>
    have h₁ (w : Point) (hw : w ∈ T) : a ≤ (step y w:ℝ)+0 := by
      rw [add_zero]
      exact hs (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hw)
        (by rintro rfl; exact hy hw)
    have h₂ := ih (hs.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) le_rfl h₁
    have ht : (step x y:ℝ)+l ≤ n := by exact_mod_cast hl
    rw [Finset.card_insert_of_notMem hy,Nat.cast_add,Nat.cast_one]
    linarith [hz y (Finset.mem_insert_self _ _)]

theorem Cover.tour (h : Cover (chart i b g) τ p u v S) (hm : 0 < m)
    (hz : travel (embed z) (project R m p) ≤ padding m τ) :
    ∃ n, Tour z n (S.image (perm hm i b g)) ∧
      (n:ℝ) ≤ m*u + v/m + 2*padding m τ*S.card := by
  induction h generalizing z with
  | empty p ha hb => exact ⟨0,by rw [Finset.image_empty]; exact .empty _ _,by
      rw [Finset.card_empty,Nat.cast_zero,mul_zero,add_zero]; positivity⟩
  | @visit p q a c u v T x h hx hc ha hb ih =>
    let y := perm hm i b g x
    have hy : travel (embed y) (project R m q) ≤ padding m τ := project_close hm hc
    obtain ⟨l,hl,hl'⟩ := ih hy
    refine ⟨step z y+l,?_,?_⟩
    · rw [Finset.image_insert]
      exact hl.with_site le_rfl
    have he : (step z y:ℝ) ≤ m*|q.1-p.1| + |q.2-p.2|/m + 2*padding m τ := by
      rw [← travel_step]
      linarith [travel_triangle (embed z) (project R m p) (embed y),
        travel_triangle (project R m p) (project R m q) (embed y),
        travel_comm (embed y) (project R m q),project_upper R m p q]
    rw [Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    have hv := div_le_div_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) m)
    rw [add_div] at hv
    linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) m)]

theorem Cover.shorten (h : Cover (chart i b g) τ p u v S) (hm : 0 < m)
    (hτ : 0 ≤ τ) {B : ℝ≥0} (hg : LipschitzWith B g)
    (hs : (S : Set Point).Pairwise (fun x y => clearance m τ B < distance x y)) :
    ∃ n, Tour (corner (project R m p)) n (S.image (perm hm i b g)) ∧
      (n:ℝ) ≤ 2*(m*u + v/m) + 4*padding m τ := by
  let e := perm hm i b g
  have hz := (corner_error (project R m p)).trans
    (le_trans (le_add_of_nonneg_left (by positivity)) (padding_bound m hτ))
  obtain ⟨l,hl,hl'⟩ := h.tour hm hz
  have he : ((↑(S.image e)) : Set Point).Pairwise
      (fun x y => 4*padding m τ ≤ (step x y:ℝ)) := by
    intro x hx y hy hne
    obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hy
    have ht := hs hx' hy' (fun h => hne (congrArg e h))
    exact (lt_of_not_ge (fun h => ht.not_ge (perm_close hm hg hτ h))).le
  have hv := spaced_card hl he (d := 4*padding m τ)
    (by have := padding_pos m hτ; positivity)
    (fun y _ => le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw [Finset.card_image_of_injective _ e.injective] at hv
  exact ⟨l,hl,by linarith⟩

end
end KPZ.Savings
