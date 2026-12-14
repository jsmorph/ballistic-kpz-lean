module

public import KPZ.Junction.Transfer

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

def travel (x y : Corner) := |y.1-x.1| + |y.2-x.2|

theorem travel_nonneg (x y : Corner) : 0 ≤ travel x y := by unfold travel; positivity

theorem travel_triangle (x y z : Corner) : travel x z ≤ travel x y + travel y z := by
  unfold travel
  linarith [abs_sub_le z.1 y.1 x.1,abs_sub_le z.2 y.2 x.2]

theorem travel_comm (x y : Corner) : travel x y = travel y x := by
  rw [travel,travel,abs_sub_comm y.1,abs_sub_comm y.2]

theorem travel_step (x y : Point) : travel (embed x) (embed y) = step x y := by
  simp only [travel,embed,step,Nat.cast_add,abs_cast,Int.cast_sub]

def corner (x : Corner) : Point := (⌊x.1⌋,⌊x.2⌋)

theorem corner_error (x : Corner) : travel (embed (corner x)) x ≤ 2 := by
  simp only [travel,embed,corner,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one x.1,Int.lt_floor_add_one x.2]

variable {m : ℕ}

theorem quotient (hm : 0 < m) (x y : ℤ) :
    (x % m + m*y) / (m:ℤ) = y ∧ (x % m + m*y) % (m:ℤ) = x % m :=
  (Int.ediv_emod_unique (by exact_mod_cast hm)).mpr
    ⟨rfl,Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩

def pack (hm : 0 < m) : Point ≃ Point where
  toFun x := (x.2 % m + m*x.1,x.2 / m)
  invFun x := (x.1 / m,x.1 % m + m*x.2)
  left_inv x := Prod.ext (quotient hm x.2 x.1).1 (by
    change (x.2 % m + m*x.1) % (m:ℤ) + m*(x.2/m) = x.2
    rw [(quotient hm _ _).2,Int.emod_add_mul_ediv])
  right_inv x := Prod.ext (by
    change (x.1 % m + m*x.2) % (m:ℤ) + m*(x.1/m) = x.1
    rw [(quotient hm _ _).2,Int.emod_add_mul_ediv]) (quotient hm x.1 x.2).1

theorem pack_first (hm : 0 < m) (x : Point) :
    |((pack hm x).1:ℝ)-m*(x.1:ℝ)| ≤ m := by
  have h : |(x.2 % m + m*x.1) - m*x.1| ≤ (m:ℤ) := by
    rw [add_sub_cancel_right,abs_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact (Int.emod_lt_of_pos _ (by positivity)).le
  change |((x.2 % m + m*x.1:ℤ):ℝ) - m*(x.1:ℝ)| ≤ m
  exact_mod_cast h

theorem pack_second (hm : 0 < m) (x : Point) :
    |((pack hm x).2:ℝ)-(x.2:ℝ)/m| ≤ 1 := by
  change |((x.2 / m:ℤ):ℝ)-(x.2:ℝ)/m| ≤ 1
  have hd : 0 < (m:ℝ) := by positivity
  rw [← mul_le_mul_iff_right₀ hd,mul_one,← abs_of_pos hd,← abs_mul,abs_of_pos hd,
    mul_sub,mul_div_cancel₀ _ hd.ne']
  have h : |(m:ℤ)*(x.2/m) - x.2| ≤ (m:ℤ) := by
    rw [abs_sub_comm,show x.2 - (m:ℤ)*(x.2/m) = x.2 % m from
      (sub_eq_iff_eq_add.mpr (Int.emod_add_mul_ediv _ _).symm),
      abs_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact (Int.emod_lt_of_pos _ (by positivity)).le
  exact_mod_cast h

end
end KPZ.Savings
