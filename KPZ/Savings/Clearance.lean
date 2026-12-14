module

public import KPZ.Savings.Permutation

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

open scoped NNReal

variable {m R : ℕ} {i : Junction.Class R} {b : Bool} {B : ℝ≥0} {g : ℝ → ℝ}
  {τ : ℝ} {x y : Point} {p : Corner}

def padding (m : ℕ) (τ : ℝ) := (2*(m:ℝ)+2)+m*τ

def clearance (m : ℕ) (τ : ℝ) (B : ℝ≥0) :=
  ⌈(1+(B:ℝ))*m*(6*padding m τ)⌉₊

theorem padding_bound (m : ℕ) (hτ : 0 ≤ τ) : 2*m+2 ≤ padding m τ :=
  le_add_of_nonneg_right (by positivity)

theorem padding_pos (m : ℕ) (hτ : 0 ≤ τ) : 0 < padding m τ :=
  lt_of_lt_of_le (by positivity) (padding_bound m hτ)

theorem project_close (hm : 0 < m) (h : travel (chart i b g x) p ≤ τ) :
    travel (embed (perm hm i b g x)) (project R m p) ≤ padding m τ := by
  apply (travel_triangle _ (project R m (chart i b g x)) _).trans
  apply add_le_add (perm_error hm i b g x)
  apply (project_upper R m _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m))
  rw [travel,mul_add]
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact add_le_add le_rfl ((div_le_self (abs_nonneg _) h₁).trans
    (le_mul_of_one_le_left (abs_nonneg _) h₁))

theorem perm_close (hm : 0 < m) (hg : LipschitzWith B g) (hτ : 0 ≤ τ)
    (h : (step (perm hm i b g x) (perm hm i b g y):ℝ) ≤ 4*padding m τ) :
    distance x y ≤ clearance m τ B := by
  let u := embed (perm hm i b g x)
  let v := embed (perm hm i b g y)
  let a := project R m (chart i b g x)
  let c := project R m (chart i b g y)
  have hx : travel a u ≤ padding m τ :=
    (travel_comm a u).le.trans ((perm_error hm i b g x).trans (padding_bound _ hτ))
  have hy : travel v c ≤ padding m τ := (perm_error hm i b g y).trans (padding_bound _ hτ)
  have he : travel u v ≤ 4*padding m τ := (travel_step _ _).le.trans h
  have h₁ : travel a c ≤ 6*padding m τ := by
    linarith [travel_triangle a u c,travel_triangle u v c]
  have h₂ := project_lower hm R (chart i b g x) (chart i b g y)
  have h₃ := coords_lower hg b (expand R i x) (expand R i y)
  rw [expand_travel] at h₃
  have hl : (step x y:ℝ) ≤ (1+(B:ℝ))*m*(6*padding m τ) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (R:ℝ)+1)
    apply h₃.trans
    apply (mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₁
      (by positivity))) (by positivity : 0 ≤ 1+(B:ℝ))).trans
    exact le_of_eq (by ring)
  apply le_trans (show distance x y ≤ step x y by unfold distance step; omega)
  exact Nat.cast_le.mp (hl.trans (Nat.le_ceil _))

end
end KPZ.Savings
