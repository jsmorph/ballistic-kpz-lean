module

public import KPZ.Narrow.Tolls
public import KPZ.Access.Range

@[expose] public section

namespace KPZ.Narrow

open MeasureTheory Set Filter Penalty Road Local Junction KPZ.Lattice
open scoped Classical
noncomputable section

variable {x y z : Point} {f : Point → ℝ} {w : List Point}
  {c : Setup} {J P T : ℕ} {ω : Inputs} {K A : ℝ}

structure Grid where
  ρ : ℕ
  m : ℕ
  r : ℕ
  space : 0 < ρ
  stretch : 0 < m
  height : 0 < r

def span (m : ℕ) := 32*(m*m)

namespace Grid

variable (g : Grid)

def a := g.ρ*g.r
def b := span g.m*g.a
def q := g.m*g.r
def run := g.b-4*g.a
def base := Access.anchor g.b g.a
def stop (z : Point) := future g.run (g.base z)
def block (x : Point) : Point := (x.1/g.q + x.2/g.q,x.1/g.q)

def Next (x y : Point) := y.1 = x.1+1 ∧ x.2 ≤ y.2 ∧ y.2 ≤ x.2+1
def Later (x y : Point) := x.2 ≤ y.2 ∧ y.2-x.2 ≤ y.1-x.1
def Follows (x y : Point) := Later x y ∧ x.1 < y.1

theorem Next.follows (h : Next x y) : Follows x y := by
  unfold Follows Later
  unfold Next at h
  omega

theorem Follows.ahead (h : Follows x y) : Ahead x y := by
  simp only [Ahead,Cone,abs_le]
  unfold Follows Later at h
  omega

theorem Later.cone (h : Later x y) : Cone x y := by
  unfold Later at h
  rw [Cone,abs_le]; omega

theorem a_pos : 0 < g.a := Nat.mul_pos g.space g.height
theorem q_pos : 0 < g.q := Nat.mul_pos g.stretch g.height

theorem span_large : 32 ≤ span g.m :=
  Nat.le_mul_of_pos_right 32 (Nat.mul_pos g.stretch g.stretch)

theorem aspect : 32*g.a ≤ g.b := Nat.mul_le_mul_right _ g.span_large

theorem run_bounds : 28*g.a ≤ g.run ∧ g.run+4*g.a = g.b := by
  unfold run
  have := g.aspect
  omega

theorem even : (g.b:ℤ) = 32*((g.m:ℤ)*g.m)*g.a := by simp [b,span]

theorem base_cone (h : Cone x y) : Cone (g.base x) (g.base y) := by
  simp only [Cone,base,Access.anchor,← sub_mul,abs_mul,Int.abs_natCast]
  exact (mul_le_mul_of_nonneg_right h (Int.natCast_nonneg g.a)).trans
    (mul_le_mul_of_nonneg_left (by have := g.aspect; omega) (sub_nonneg.mpr h.time))

theorem base_next (h : Next x y) (ha : J ≤ g.a) : Slow J (g.base x) (g.base y) := by
  have hc := g.aspect
  have hh := mul_le_mul_of_nonneg_right
    (by unfold Next at h; omega : y.2-x.2 ≤ 1) (Int.natCast_nonneg g.a)
  have hl := mul_nonneg (sub_nonneg.mpr h.2.1) (Int.natCast_nonneg g.a)
  rw [one_mul] at hh
  simp only [Slow,base,Access.anchor,h.1,add_mul,one_mul,← sub_mul]
  rw [abs_of_nonneg hl]
  omega

theorem reserve (h : Next x y) (ha : J ≤ g.a) : Slow J (g.stop x) (g.base y) := by
  have hh := mul_le_mul_of_nonneg_right
    (by unfold Next at h; omega : y.2-x.2 ≤ 1) (Int.natCast_nonneg g.a)
  have hl := mul_nonneg (sub_nonneg.mpr h.2.1) (Int.natCast_nonneg g.a)
  have := g.run_bounds
  rw [one_mul] at hh
  simp only [Slow,stop,future,base,Access.anchor,h.1,add_mul,one_mul,← sub_mul]
  rw [abs_of_nonneg hl]
  omega

end Grid

end
end KPZ.Narrow
