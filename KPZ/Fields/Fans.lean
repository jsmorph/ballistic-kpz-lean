module

public import KPZ.Fields.Routes

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

namespace Fan

variable {m : ℕ}

def index (n : ℕ) (i : Fin m) := ⌊(i.val : ℝ)*2^n/m⌋₊

private theorem index_lt (n : ℕ) (i : Fin m) : index n i < 2^n := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast i.pos
  rw [index,Nat.floor_lt (by positivity),div_lt_iff₀ hp]
  push_cast
  rw [mul_comm (2^n : ℝ)]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt) (by positivity)

def select (m n k : ℕ) : ℤ := ⌊(k : ℝ) * m / 2^n⌋

def node (n : ℕ) (i : Fin m) := select m n (index n i)

def site (i : Fin m) : ℤ := i.val

theorem node_zero (m : ℕ) : (node 0 : Fin m → ℤ) = fun _ => 0 := by
  funext i
  have h := index_lt 0 i
  rw [pow_zero] at h
  simp [node,select,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)]

theorem node_bounds (n : ℕ) (i : Fin m) :
    (node n i : ℝ) ≤ site i ∧ (site i : ℝ) ≤ node n i + (m : ℝ)/2^n + 1 := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast i.pos
  have h₀ : 0 < (2 : ℝ)^n := by positivity
  have hi : (index n i : ℝ) ≤ (i.val : ℝ)*2^n/m := Nat.floor_le (by positivity)
  have hj : (i.val : ℝ)*2^n/m < index n i + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hp] at hi
  rw [div_lt_iff₀ hp,add_mul,one_mul] at hj
  unfold node select site
  push_cast
  refine ⟨(Int.floor_le _).trans ((div_le_iff₀ h₀).mpr hi),?_⟩
  have h₁ : (i.val : ℝ) ≤ (index n i : ℝ)*m/2^n + m/2^n := by
    rw [← add_div,le_div_iff₀ h₀]
    exact hj.le
  linarith only [h₁,Int.lt_floor_add_one ((index n i : ℝ)*m/2^n)]

theorem node_close (n : ℕ) (i : Fin m) :
    |(node (n+1) i : ℝ) - node n i| ≤ (m : ℝ)/2^n + 1 := by
  have hh : (m : ℝ)/2^(n+1) ≤ (m : ℝ)/2^n :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (by rw [pow_succ]; linarith [show 0 < (2 : ℝ)^n by positivity])
  rw [abs_le]
  constructor <;> linarith only [node_bounds n i,node_bounds (n+1) i,hh]

theorem site_close (n : ℕ) (i : Fin m) :
    |(site i : ℝ) - node n i| ≤ (m : ℝ)/2^n + 1 := by
  obtain ⟨h₁,h₂⟩ := node_bounds n i
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

theorem nodes_count (m n : ℕ) :
    pairCount (node n : Fin m → ℤ) (node (n+1)) ≤ 2 * 4^n := by
  let f (n : ℕ) := (Finset.range (2^n)).image (select m n)
  have h (n : ℕ) : (f n).card ≤ 2^n := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hh (n : ℕ) (i : Fin m) : node n i ∈ f n :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (index_lt n i))
  apply le_trans (b := (f n ×ˢ f (n+1)).card)
  · apply Finset.card_le_card
    rw [Finset.image_subset_iff]
    exact fun i _ => Finset.mem_product.mpr ⟨hh n i,hh (n+1) i⟩
  rw [Finset.card_product]
  apply (Nat.mul_le_mul (h n) (h (n+1))).trans_eq
  rw [pow_succ,← mul_assoc,← mul_pow]
  exact Nat.mul_comm _ _

theorem sites_count (m n : ℕ) :
    pairCount (node n : Fin m → ℤ) site ≤ m :=
  Finset.card_image_le.trans_eq (by simp)

end Fan

end
end KPZ.Fields
