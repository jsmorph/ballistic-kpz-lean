module

public import KPZ.Savings.Coordinates

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

variable {m R : ℕ} {b : Bool} {B : ℝ} {g : ℝ → ℝ}

def row (i : Junction.Class R) (g : ℝ → ℝ) (j : ℤ) :=
  ((i.1.val:ℝ)-g (i.2.val+((R:ℝ)+1)*j))/((R:ℝ)+1)

def shift (i : Junction.Class R) (g : ℝ → ℝ) : Point ≃ Point where
  toFun x := (x.1 + ⌊row i g x.2⌋, x.2)
  invFun x := (x.1 - ⌊row i g x.2⌋, x.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl

def perm (hm : 0 < m) (i : Junction.Class R) (b : Bool) (g : ℝ → ℝ) : Point ≃ Point :=
  ((orient b).trans (shift (orient b i) g)).trans (pack hm)

def chart (i : Junction.Class R) (b : Bool) (g : ℝ → ℝ) (x : Point) :=
  coords b g (expand R i x)

theorem chart_first (i : Junction.Class R) (x : Point) :
    (chart i b g x).1 / ((R:ℝ)+1) =
      (orient b x).1 + row (orient b i) g (orient b x).2 := by
  simp only [chart,coords,orient_expand]
  simp only [row,expand,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem chart_second (i : Junction.Class R) (x : Point) :
    (chart i b g x).2 / ((R:ℝ)+1) =
      (orient b x).2 + ((orient b i).2.val:ℝ) / ((R:ℝ)+1) := by
  simp only [chart,coords,orient_expand]
  simp only [expand,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_one]
  field_simp
  exact add_comm _ _

theorem shift_first (hm : 0 < m) (i : Junction.Class R) (x : Point) :
    |((perm hm i b g x).1:ℝ) - (project R m (chart i b g x)).1| ≤ 2*m := by
  let j := orient b i
  let y := orient b x
  let v := row j g y.2
  have he : |((shift j g y).1:ℝ) - ((y.1:ℝ)+v)| ≤ 1 := by
    change |((y.1+⌊v⌋:ℤ):ℝ)-((y.1:ℝ)+v)| ≤ 1
    rw [Int.cast_add,add_sub_add_left_eq_sub,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one v]
  simp only [project,chart_first]
  apply (abs_sub_le _ ((m:ℝ)*(shift j g y).1) _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (show 0 < (m:ℝ) by positivity)]
  have hh : |((perm hm i b g x).1:ℝ)-m*((shift j g y).1:ℝ)| ≤ m := pack_first hm _
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m)]

theorem shift_second (hm : 0 < m) (i : Junction.Class R) (x : Point) :
    |((perm hm i b g x).2:ℝ) - (project R m (chart i b g x)).2| ≤ 2 := by
  let j := orient b i
  let y := orient b x
  have he : (j.2.val:ℝ) / ((R:ℝ)+1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast j.2.isLt.le)
  have hh : |((perm hm i b g x).2:ℝ)-(y.2:ℝ)/m| ≤ 1 := pack_second hm (shift j g y)
  simp only [project,chart_second]
  apply (abs_sub_le _ ((y.2:ℝ)/m) _).trans
  change _ + |(y.2:ℝ)/m - (y.2 + (j.2.val:ℝ) / ((R:ℝ)+1))/m| ≤ 2
  rw [add_div,sub_add_cancel_left,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (j.2.val:ℝ) / ((R:ℝ)+1) / m)]
  linarith [div_le_self (by positivity : 0 ≤ (j.2.val:ℝ)/((R:ℝ)+1))
    (show (1:ℝ) ≤ m by exact_mod_cast hm)]

theorem perm_error (hm : 0 < m) (i : Junction.Class R) (b : Bool) (g : ℝ → ℝ)
    (x : Point) :
    travel (embed (perm hm i b g x)) (project R m (chart i b g x)) ≤ 2*m+2 := by
  rw [travel_comm]
  exact add_le_add (shift_first hm i x) (shift_second hm i x)

end
end KPZ.Savings
