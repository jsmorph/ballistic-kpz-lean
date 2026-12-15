module

public import KPZ.Centered.Classification
public import KPZ.Fields.PowerBounds

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

variable {t : ℝ≥0} {a b d : ℤ} {R C D : ℝ} {k : ℕ}

private theorem extend_pos (h : MeanMonge t R 1) (hn : 0 ≤ d) (k : ℕ)
    (hr : |(a:ℝ)| + k*|(d:ℝ)| ≤ R) :
    k*(B t (a+d)-B t a-1) ≤ B t (a+k*d) - B t a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr' : |(a:ℝ)| + k*|(d:ℝ)| ≤ R := by
      rw [Nat.cast_succ,add_mul,one_mul] at hr
      linarith only [hr,abs_nonneg (d:ℝ)]
    specialize ih hr'
    have hl : |(a:ℝ)| ≤ R := (le_add_of_nonneg_right (by positivity)).trans hr'
    have hx : |((a+↑(k+1:ℕ)*d:ℤ):ℝ)-↑(0:ℤ)| ≤ R := by
      rw [Int.cast_zero,sub_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      apply (abs_add_le _ _).trans
      rwa [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k+1))]
    have he := h 0 (k*d) (a+k*d) (a+↑(k+1:ℕ)*d) (by positivity)
      (by rw [Nat.cast_add,Nat.cast_one,add_mul];linarith) hx
      (by rw [Int.cast_add,add_sub_cancel_right]; exact hl)
    rw [sub_zero,sub_zero,add_sub_cancel_right,
      show a+↑(k+1:ℕ)*d-↑k*d = a+d by push_cast;ring] at he
    rw [Nat.cast_succ]
    linarith only [ih,he]

private theorem extend (h : MeanMonge t R 1) (k : ℕ)
    (hr : |(a:ℝ)| + k*|(d:ℝ)| ≤ R) :
    k*(B t (a+d)-B t a-1) ≤ B t (a+k*d) - B t a := by
  rcases le_total 0 d with hd|hd
  · exact extend_pos h hd k hr
  have he := extend_pos (a := -a) h (neg_nonneg.mpr hd) k (by simpa using hr)
  simpa only [mul_neg,← neg_add,B_even] using he

structure MeanBound (t : ℝ≥0) (R C : ℝ) (k : ℕ) : Prop where
  positive : 0 < k
  monge : MeanMonge t R 1
  cost : ∀ x : ℤ, |(x:ℝ)| ≤ R → B t x ≤ C*beta t*k

theorem MeanBound.secant (h : MeanBound t R C k) (hr : |(a:ℝ)| + k*|(b:ℝ)-a| ≤ R) :
    B t b - B t a ≤ (C+1)*beta t := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast h.positive
  have hd := extend (a := a) (d := b-a) h.monge k (by rwa [Int.cast_sub])
  rw [add_sub_cancel] at hd
  have he : |((a+↑k*(b-a):ℤ):ℝ)| ≤ R := by
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sub]
    apply (abs_add_le _ _).trans
    rwa [abs_mul,abs_of_pos hp]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hd,h.cost _ he,B_nonneg t a,
    mul_le_mul_of_nonneg_left (beta_one_le t) hp.le]

theorem MeanBound.difference (h : MeanBound t R C k) (ha : |(a:ℝ)| + k*|(b:ℝ)-a| ≤ R)
    (hb : |(b:ℝ)| + k*|(b:ℝ)-a| ≤ R) :
    |B t b - B t a| ≤ (C+1)*beta t := by
  rw [abs_sub_comm (b:ℝ) a] at hb
  exact abs_sub_le_iff.mpr ⟨h.secant ha,h.secant hb⟩

namespace Regime

variable (A₀ : Regime)
include A₀

theorem local_means (hw : WindowTail) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ D : ℝ, 1 ≤ D →
      (t:ℝ) ≤ D^p ∨
        10*D*spatialWidth t ≤ t/4 ∧ MeanBound t (10*D*spatialWidth t) C ⌈D^p⌉₊ := by
  obtain ⟨A,q,δ,hA,hq,hδ,h⟩ := poly_shape hw A₀.contraction (by norm_num : (1:ℝ) ≤ 10)
    zero_le_one
  obtain ⟨L,hL,hl⟩ := A₀.mean_shape
  have hq' : (1/2:ℝ) < 1 := by norm_num
  let p := max 1 (max q δ⁻¹)
  have hp : 1 ≤ p := le_max_left _ _
  have hp₀ := zero_lt_one.trans_le hp
  have hpq : q ≤ p := (le_max_left _ _).trans (le_max_right _ _)
  have hpδ : δ⁻¹ ≤ p := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L*(A+1),p,one_le_mul_of_one_le_of_one_le hL (by linarith),hp,?_⟩
  filter_upwards [h,hl,mean_monge hq',eventually_ge_atTop 1] with t h hl hm ht D hD
  rcases le_or_gt (t:ℝ) (D^p) with hd|hd
  · exact Or.inl hd
  have hD₀ := zero_lt_one.trans_le hD
  have he : D ≤ (t:ℝ)^δ := by
    have h₁ := (rpow_le_rpow_of_exponent_le hD hpδ).trans hd.le
    simpa [rpow_inv_rpow hD₀.le hδ.ne'] using rpow_le_rpow (by positivity) h₁ hδ.le
  obtain ⟨hr,hs⟩ := h D hD he
  rw [rpow_one] at hr
  simp only [rpow_one] at hs
  have hb := beta_pos t
  have hl' := zero_lt_one.trans_le hL
  have hk := Nat.le_ceil (D^p)
  refine Or.inr ⟨hr,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · intro a b c d hab hcd had hbc
    have ht₀ := t.coe_nonneg
    apply (hm a b c d hab hcd (by linarith) (by linarith)).trans
    exact add_le_add le_rfl (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos (reachRate_pos hq')).le) t.coe_nonneg))
  intro x hx
  have he' := hs 0 x (by rw [Int.cast_zero,abs_zero];exact (abs_nonneg _).trans hx) hx
  rw [shapeCost,Int.cast_zero,sub_zero] at he'
  have ht₀ := t.coe_nonneg
  apply (hl t le_rfl (by linarith) x (by linarith)).trans
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl'.le
  have h₁ := rpow_le_rpow_of_exponent_le hD hpq
  linarith only [he',mul_le_mul_of_nonneg_left (h₁.trans hk) (show 0 ≤ A*beta t by positivity),
    mul_le_mul_of_nonneg_left ((one_le_rpow hD hp₀.le).trans hk) hb.le]

end Regime

end
end KPZ.Centered
