module

public import KPZ.Offers.Rapid

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Diameter

variable {X γ : ℝ}

theorem grid_size (hX : 8 ≤ X) (hn : 0 < n) (hh : A * X^6 ≤ 45*n) :
    (n:ℝ)*A ≤ ((n:ℝ)/X^2)^2 := by
  have hp : 0 < X := by linarith
  have h₂ : 45 ≤ X^2 := by nlinarith
  rw [div_pow,← pow_mul,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < X^2 by positivity)
  calc
    _ = (n:ℝ)*(A*X^6) := by ring
    _ ≤ (n:ℝ)*(45*n) := by gcongr
    _ = (n:ℝ)^2*45 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem loss_bound (h : Panels t n R m C p X) (hX : 1 ≤ X)
    (he : exp (-(n:ℝ)) ≤ 1/(n:ℝ)^(2*m+2)) :
    loss t n R m C p X ≤ (1+4*C/p)/X^(2*m+1) := by
  have hn := h.count
  have hp := h.prob
  have hx := h.scale
  have ha : 2*(R/(cellSize t:ℝ))+5 ≤ (n:ℝ) := by
    have hu := h.size.trans (pow_le_pow_left₀ (by positivity)
      (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hX)) _)
    rw [sq] at hu
    exact le_of_mul_le_mul_left hu (by positivity)
  have hxn := (le_self_pow₀ hX (by decide : 2 ≠ 0)).trans h.tests
  unfold loss
  rw [add_div]
  apply add_le_add (le_trans (mul_le_mul ha he (exp_pos _).le (Nat.cast_nonneg _)) ?_)
  · apply le_of_eq
    rw [pow_succ]
    field_simp
  · apply le_trans _ (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ hx.le hxn (2*m+1)))
    rw [show 2*m+2 = (2*m+1)+1 by omega,pow_succ]
    exact le_of_eq (by field_simp)

theorem budget (hX : 1 ≤ X) (hC : 0 < C) (hp : 0 < p)
    (hK : K ≤ 9*X^(2*m)) (hk : 0 ≤ K)
    (hu : u ≤ 1/X^(2*m+1)) (hv : v ≤ (1+4*C/p)/X^(2*m+1)) :
    u + (K*v + 4/(p*X) * (13 + K*u)) ≤ (1+9*(1+4*C/p)+88/p)/X := by
  have hx := zero_lt_one.trans_le hX
  have h₁ := mul_le_mul_of_nonneg_left hu hk
  have h₂ : K*u ≤ 9 := by
    apply h₁.trans
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    exact hK.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hX (by omega : 2*m ≤ 2*m+1)) (by norm_num))
  have h₃ : u ≤ 1/X := hu.trans (one_div_le_one_div_of_le hx (le_self_pow₀ hX (by omega)))
  have h₄ : K*v ≤ 9*(1+4*C/p)/X := by
    apply (mul_le_mul_of_nonneg_left hv hk).trans
    apply (mul_le_mul_of_nonneg_right hK (by positivity)).trans
    rw [pow_succ]
    exact le_of_eq (by field_simp)
  apply (add_le_add h₃ (add_le_add h₄
    (mul_le_mul_of_nonneg_left (add_le_add_right h₂ 13) (by positivity)))).trans
  exact le_of_eq (by field_simp; ring)

theorem cut_bound {J : Prizes} (τ : ℝ) (hX : 8 ≤ X)
    (h : Panels t n (2*span X S) m C p X)
    (ha : 0 < a) (hN : a+S ≤ N) (hS : S = n*t)
    (hA : 0 ≤ A) (hA' : A ≤ beta t/2) (hJ : (J.indices.card:ℝ) ≤ X^m)
    (ht : (N:ℝ)/S ≤ X^m)
    (he : exp (-(n:ℝ)) ≤ 1/(n:ℝ)^(2*m+2))
    (hf : process.real {ξ | ¬ Ready J a S N A (n*beta t) (span X S)
      (labels J S N (span X S)) ξ} ≤ 1/X^(2*m+1)) :
    process.real (Failure J a N τ A (span X S)) ≤ (1+9*(1+4*C/p)+88/p)/X := by
  have hx : 1 ≤ X := by linarith
  have ht' := h.time
  have hn := h.count
  have hs : 0 < S := by rw [hS]; positivity
  have hd : 0 < span X S := Nat.ceil_pos.mpr (mul_pos (zero_lt_one.trans_le hx) (spatialWidth_pos hs))
  have hv : ((labels J S N (span X S)).card:ℝ) ≤ 9*X^(2*m) := by
    apply (labels_card J _ hs ((le_add_of_nonneg_left a.coe_nonneg).trans hN)).trans
    apply (mul_le_mul hJ (mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 9 by norm_num))
      (by positivity) (by positivity)).trans
    rw [two_mul,pow_add]
    exact le_of_eq (by ring)
  exact (aggregate J τ h ha hN hS hA hA' hd (ready_measurable _ _ _ _ _ _ _ _).compl
    (Eventually.of_forall fun _ he => not_not.mp he)).trans
      (budget hx h.bound h.prob hv (Nat.cast_nonneg _) hf (loss_bound h hx he))

end
end KPZ.Offers
