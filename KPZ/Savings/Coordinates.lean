module

public import KPZ.Savings.Pack

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

open scoped NNReal

variable {m R : ℕ} {b : Bool} {B : ℝ≥0} {g : ℝ → ℝ}

def orient {α : Type*} (b : Bool) : (α × α) ≃ (α × α) :=
  if b then Equiv.prodComm _ _ else Equiv.refl _

def coords (b : Bool) (g : ℝ → ℝ) (x : Point) : Corner :=
  (((orient b x).1:ℝ)-g (orient b x).2,(orient b x).2)

theorem travel_orient (b : Bool) (x y : Point) :
    travel (embed (orient b x)) (embed (orient b y)) = travel (embed x) (embed y) := by
  cases b <;> simp [travel,embed,orient,add_comm]

theorem coords_lower (hg : LipschitzWith B g) (b : Bool) (x y : Point) :
    travel (embed x) (embed y) ≤ (1+(B:ℝ))*travel (coords b g x) (coords b g y) := by
  rw [← travel_orient b]
  simp only [travel,embed,coords]
  have h (a c u v : ℝ) : |c-a| ≤ |c-g v-(a-g u)| + B*|v-u| := by
    rw [show c-a = c-g v-(a-g u)+(g v-g u) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (by simpa [Real.dist_eq] using hg.dist_le_mul v u))
  linarith [h (orient b x).1 (orient b y).1 (orient b x).2 (orient b y).2,
    mul_nonneg B.coe_nonneg (abs_nonneg
      (((orient b y).1:ℝ)-g (orient b y).2 - ((orient b x).1-g (orient b x).2)))]

theorem orient_expand (b : Bool) (i : Junction.Class R) (x : Point) :
    orient b (expand R i x) = expand R (orient b i) (orient b x) := by
  cases b <;> rfl

theorem expand_travel (i : Junction.Class R) (x y : Point) :
    travel (embed (expand R i x)) (embed (expand R i y)) =
      ((R:ℝ)+1)*(step x y:ℝ) := by
  rw [← travel_step]
  simp only [travel,expand,embed,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,
    Nat.cast_add,Nat.cast_one,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < (R:ℝ)+1),mul_add]

def project (R m : ℕ) (x : Corner) : Corner :=
  (m*(x.1/((R:ℝ)+1)),(x.2/((R:ℝ)+1))/m)

theorem project_travel (R m : ℕ) (p q : Corner) :
    travel (project R m p) (project R m q) =
      m*(|q.1-p.1|/((R:ℝ)+1)) + |q.2-p.2|/((R:ℝ)+1)/m := by
  simp only [travel,project,← mul_sub,← sub_div,abs_div,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),abs_of_pos (by positivity : 0 < (R:ℝ)+1)]

theorem project_upper (R m : ℕ) (p q : Corner) :
    travel (project R m p) (project R m q) ≤ m*|q.1-p.1| + |q.2-p.2|/m := by
  rw [project_travel]
  have h : 1 ≤ (R:ℝ)+1 := by simp
  exact add_le_add (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) h) (by positivity))
    (div_le_div_of_nonneg_right (div_le_self (abs_nonneg _) h) (by positivity))

theorem project_lower (hm : 0 < m) (R : ℕ) (p q : Corner) :
    travel p q ≤ ((R:ℝ)+1)*m*travel (project R m p) (project R m q) := by
  rw [project_travel,travel]
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)^2-1 by nlinarith) (abs_nonneg (q.1-p.1))]

end
end KPZ.Savings
