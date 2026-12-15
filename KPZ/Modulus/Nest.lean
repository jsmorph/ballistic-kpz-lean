module

public import KPZ.Modulus.Geometry

@[expose] public section

namespace KPZ.Modulus

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set

variable {F : Passage} {ν : FieldLaw} {τ σ : Time}
  {a b c d e f g p q r s t u v x x' y y' z α β ε η : ℝ}
  {A B C D H K L M N Q R T U X Y Z : ℝ} {i j n m : ℕ}

def cut (τ : Time) : ℕ → Time
  | 0 => τ
  | n+1 => left (cut τ n)

@[simp] theorem cut_zero (τ : Time) : cut τ 0 = τ := rfl

theorem cut_succ (τ : Time) (n : ℕ) : cut τ (n+1) = left (cut τ n) := rfl

theorem cut_shift (τ : Time) (n : ℕ) : cut (left τ) n = cut τ (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg left ih

theorem width_cut (τ : Time) (n : ℕ) :
    canonicalWidth (cut τ n) = canonicalWidth τ/4^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [cut_succ,width_left,ih,pow_succ]; ring

theorem width_shorter (τ : Time) (n : ℕ) :
    canonicalWidth (cut τ n) ≤ canonicalWidth τ := by
  rw [width_cut]
  exact div_le_self (canonicalWidth_pos τ).le (one_le_pow₀ (by norm_num))

def Regular (C p u : ℝ) (F : Passage) (s : ℝ) (τ : Time) (n : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ n → Shape C p u F s (cut τ i) ∧
    Shape C p u F (s+(left (cut τ i)).val) (right (cut τ i))

theorem Regular.left (h : Regular C p u F s τ (n+1)) :
    Regular C p u F s (left τ) n := by
  intro i hi
  rw [cut_shift]
  exact h _ (Nat.succ_le_succ hi)

theorem Budget.decrease (h : Budget C p M u d Q) (hg : Geometry F)
    (hs : Regular C p u F s τ n)
    (hw : canonicalWidth (cut τ n) ≤ 4*d) (hd : d ≤ Q*canonicalWidth (cut τ n))
    (hx : |x| ≤ M) (hx' : |x-x'| ≤ d) (hy : |y-x| ≤ Q^p*canonicalWidth τ) :
    observe F s τ x y - observe F s τ x' y ≤ 20*√d*(Q^p)^2 := by
  induction n generalizing τ y with
  | zero => exact h.terminal (hs 0 le_rfl).1 hw hd hx hx' hy
  | succ n ih =>
    have hc := Modulus.split hg s τ x y
    obtain ⟨z,hz⟩ := hc.1
    rw [← cut_shift] at hw hd
    have hd' := hd.trans (mul_le_mul_of_nonneg_left (width_shorter _ _) h.pos.le)
    have hz' := h.contraction (hs 0 (Nat.zero_le _)).1 (hs.left 0 (Nat.zero_le _)).1
      (hs 0 (Nat.zero_le _)).2 hd' hx hy hz
    have hh := ih hs.left hw hd hz'
    have hg' := (Modulus.split hg s τ x' y).2 (mem_range_self z)
    dsimp only at hz hg'
    linarith only [hz,hh,hg']

theorem Budget.fluctuation (h : Budget C p M u d Q) (hg : Geometry F)
    (hs : Regular C p u F s τ n)
    (hw : canonicalWidth (cut τ n) ≤ 4*d) (hd : d ≤ Q*canonicalWidth (cut τ n))
    (hτ : 2*M ≤ Q*canonicalWidth τ)
    (hx : |x| ≤ M) (hx' : |x'| ≤ M) (hy : |y| ≤ M) (hd' : |x-x'| ≤ d) :
    |observe F s τ x y - observe F s τ x' y| ≤ 20*√d*(Q^p)^2 := by
  have hb := hτ.trans (mul_le_mul_of_nonneg_right h.high (canonicalWidth_pos τ).le)
  have hz {z : ℝ} (hz : |z| ≤ M) : |y-z| ≤ Q^p*canonicalWidth τ :=
    (abs_sub y z).trans ((add_le_add hy hz).trans (by rw [← two_mul];exact hb))
  rw [abs_le]
  refine ⟨?_,h.decrease hg hs hw hd hx hd' (hz hx)⟩
  rw [abs_sub_comm] at hd'
  linarith only [h.decrease hg hs hw hd hx' hd' (hz hx')]

end
end KPZ.Modulus
