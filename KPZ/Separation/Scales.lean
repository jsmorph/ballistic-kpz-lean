module

public import KPZ.Separation.Iteration
public import KPZ.Road.Price

@[expose] public section

namespace KPZ.Separation

open Real Filter Topology Road
noncomputable section

structure PriceScales where
  s : ℝ
  M : ℕ
  params : Parameters s M
  K : ℝ
  large : 200 ≤ K
  L : ℕ
  multiplier : 2 ≤ L
  C : ℝ
  cost : (L:ℝ) ≤ C
  m : ℕ
  discount : 8*K*C ≤ 4^m
  f : ℝ
  factor : 0 < f
  small : f < 1
  rounds : f*(4*K)^m < 1
  increase : K*(K*C/L)*f ≤ 1
  H : ℝ
  size : K ≤ H/2
  fine : 10*M ≤ 1/(100*K)*H
  group : 1000/s ≤ H/2

namespace PriceScales

def δ (a : PriceScales) := 1/(100*a.K)
def slope (a : PriceScales) := (1-a.s)/(1+a.s)
def ratio (a : PriceScales) := a.K*a.C/a.L
def rate (a : PriceScales) (i : ℕ) := a.ratio * level a.f (i+1)

variable (a : PriceScales)

theorem K_pos : 0 < a.K := by linarith [a.large]
theorem L_pos : 0 < a.L := lt_of_lt_of_le (by decide) a.multiplier
theorem C_pos : 0 < a.C := (Nat.cast_pos.mpr a.L_pos).trans_le a.cost
theorem H_one : 1 ≤ a.H := by linarith [a.size,a.large]

theorem spacing : Spacing a.δ := by
  have := a.K_pos
  exact ⟨one_div_pos.mpr (by positivity),by
    rw [δ,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [a.large]⟩

theorem expand : 100*a.δ = 1/a.K := by
  have := a.K_pos
  unfold δ
  field_simp

theorem expand_small : (1+1/a.K)*(199/200) ≤ 1 := by
  have hh : 1/a.K ≤ 1/200 := one_div_le_one_div_of_le (by norm_num) a.large
  linarith

theorem ratio_lower : a.K ≤ a.ratio := by
  unfold ratio
  rw [le_div_iff₀ (Nat.cast_pos.mpr a.L_pos)]
  exact mul_le_mul_of_nonneg_left a.cost a.K_pos.le

theorem ratio_pos : 0 < a.ratio := a.K_pos.trans_le a.ratio_lower

theorem rate_pos (i : ℕ) : 0 < a.rate i :=
  mul_pos a.ratio_pos (level_pos a.factor _)

theorem rate_succ (i : ℕ) : a.rate (i+1) = a.f * a.rate i := by
  rw [rate,rate,level_succ _ (i+1)]
  ring

theorem rate_scale (i : ℕ) : a.K * level a.f (i+1) = a.rate i * a.L / a.C := by
  have := a.C_pos
  have := a.L_pos
  unfold rate ratio
  field_simp

theorem rate_large (i : ℕ) : a.K * a.rate i ≤ level a.f i := by
  rw [rate,level_succ]
  have hl := mul_le_mul_of_nonneg_right a.increase (level_pos a.factor i).le
  unfold ratio
  linarith

theorem slope_bounds : 0 < a.slope ∧ a.slope ≤ 1 := by
  have hs := a.params.positive
  have hh : a.s < 1 := by linarith [a.params.small]
  rw [slope]
  exact ⟨div_pos (by linarith) (by positivity),by
    rw [div_le_iff₀ (by positivity)]; linarith⟩

end PriceScales

variable {a : PriceScales} {Λ i n : ℕ} {x : ℝ} {w : ℕ → ℝ}

structure Eligible (a : PriceScales) (Λ : ℕ) (w : ℕ → ℝ) (i n : ℕ) (x : ℝ) : Prop where
  admissible : Admissible a.M n x
  band : Band a.δ w i x
  large : a.H ≤ n*w (i+1)
  bound : price Λ a.s n x ≤ a.rate i * n

theorem Eligible.size (h : Eligible a Λ w i n x) (hw : Widths Λ a.f w) :
    a.H/2 ≤ n*x := by
  have he := mul_le_mul_of_nonneg_left (h.band.fits hw a.spacing).1 (Nat.cast_nonneg (α := ℝ) n)
  linarith [h.large,a.H_one]

structure LeastPrices (a : PriceScales) (Λ : ℕ) (w : ℕ → ℝ) (n : ℕ → ℕ) (x : ℕ → ℝ) : Prop
    extends Widths Λ a.f w where
  valid : ∀ i, Eligible a Λ w i (n i) (x i)
  least : ∀ i m y, Eligible a Λ w i m y → n i ≤ m

def budget (a : PriceScales) (n : ℕ → ℕ) (i : ℕ) := a.rate i * n i

end
end KPZ.Separation
