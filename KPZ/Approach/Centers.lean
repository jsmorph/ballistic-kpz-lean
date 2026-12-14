module

public import KPZ.Approach

@[expose] public section

namespace KPZ.Approach

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {σ R : ℝ} {s : ℕ}

def center (σ R a : ℝ) (s j : ℕ) := ⌊a+σ*((4*R+5)*(j+1 : ℝ)*s)⌋

theorem center_error (hσ : σ = 1 ∨ σ = -1) (R a : ℝ) (s j : ℕ) :
    |σ*((center σ R a s j : ℝ)-a) - (4*R+5)*(j+1 : ℝ)*s| ≤ 1 := by
  unfold center
  have h1 := Int.floor_le (a+σ*((4*R+5)*(j+1 : ℝ)*s))
  have h2 := Int.lt_floor_add_one (a+σ*((4*R+5)*(j+1 : ℝ)*s))
  rw [abs_le]
  rcases hσ with rfl|rfl <;> constructor <;> linarith

theorem center_pairwise (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) (hs : (1:ℝ) ≤ s)
    (a : ℕ → ℝ) :
    Pairwise (fun i j => 2*(R*s) < |((center σ R (a i) s i : ℝ)-a i) -
      ((center σ R (a j) s j : ℝ)-a j)|) := by
  let f (j : ℕ) := (center σ R (a j) s j : ℝ)-a j
  have hlt {i j : ℕ} (hij : i < j) : 2*(R*s) < |f i - f j| := by
    have hi := (abs_le.mp (center_error hσ R (a i) s i)).2
    have hj := (abs_le.mp (center_error hσ R (a j) s j)).1
    have hl : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*R+5)) (Nat.cast_nonneg s)
    have hsep : 2*(R*s) < σ*(f j-f i) := by
      unfold f
      linarith [mul_nonneg hR.le (Nat.cast_nonneg s : (0:ℝ) ≤ _)]
    apply hsep.trans_le
    rw [abs_sub_comm]
    apply (le_abs_self _).trans
    rw [abs_mul,show |σ| = 1 by rcases hσ with rfl|rfl <;> simp,one_mul]
  intro i j hij
  change 2*(R*s) < |f i - f j|
  rcases lt_or_gt_of_ne hij with hi|hi
  · exact hlt hi
  · rw [abs_sub_comm]; exact hlt hi

theorem center_side (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) (hs : (1:ℝ) ≤ s)
    {a : ℝ} {j : ℕ} {y : ℤ} (hy : y ∈ band (center σ R a s j) (R*s)) :
    0 < σ*((y:ℝ)-a) ∧ |(y:ℝ)-a| ≤ (5*R+6)*((j+1:ℝ)*s) := by
  have hσ' : |σ| = 1 := by rcases hσ with rfl|rfl <;> simp
  have he := abs_le.mp (center_error hσ R a s j)
  have h := mem_band.mp hy
  have hm : |σ*((y:ℝ)-center σ R a s j)| ≤ R*s := by
    rw [abs_mul,hσ',one_mul]
    exact h
  have h₁ : (s:ℝ) ≤ (j+1:ℝ)*s := le_mul_of_one_le_left (by positivity) (by simp)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hR.le
  have h₃ := mul_nonneg hR.le (Nat.cast_nonneg s : (0:ℝ) ≤ _)
  have hp : 0 < σ*((y:ℝ)-a) := by linarith [(abs_le.mp hm).1]
  refine ⟨hp,?_⟩
  rw [show |(y:ℝ)-a| = σ*((y:ℝ)-a) by
    conv_rhs => rw [← abs_of_pos hp,abs_mul,hσ',one_mul]]
  linarith [(abs_le.mp hm).2]

end
end KPZ.Approach
