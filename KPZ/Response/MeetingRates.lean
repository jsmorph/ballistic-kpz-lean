module

public import KPZ.Response.MeetingAvoidance

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Meeting

variable {N t T : ℝ≥0} {n : ℕ} {α σ γ X Y U C d q c L : ℝ}

theorem meeting_scale (hN : 1 ≤ N) (hα : 0 < α) (hα' : 2*α ≤ 1)
    (hT : 6*(T:ℝ) ≤ (N:ℝ)^α) :
    ∃ n : ℕ, (N:ℝ)^α ≤ n ∧ (n:ℝ) ≤ 2*(N:ℝ)^α ∧ ∃ t : ℝ≥0,
      0 < t ∧ T ≤ t ∧ t ≤ N ∧ (n:ℝ≥0)*t = N/3 ∧ (N:ℝ)/t = 3*n := by
  let n := ⌈(N:ℝ)^α⌉₊
  have h : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₀ := zero_lt_one.trans_le hN
  have h₁ := one_le_rpow h hα.le
  have h₂ : (N:ℝ)^α ≤ (n:ℝ) := Nat.le_ceil _
  have h₃ : (n:ℝ) ≤ 2*(N:ℝ)^α :=
    (Nat.ceil_lt_add_one (zero_le_one.trans h₁)).le.trans (by linarith only [h₁])
  have hn : 0 < n := Nat.ceil_pos.mpr (zero_lt_one.trans_le h₁)
  let t := N/3/n
  have ht : 0 < t := by unfold t; positivity
  have he : (n:ℝ≥0)*t = N/3 := mul_div_cancel₀ _ (by positivity)
  have hr : (N:ℝ)/t = 3*n := by
    rw [div_eq_iff (NNReal.coe_pos.mpr ht).ne']
    have hu := congrArg NNReal.toReal he
    push_cast at hu
    linarith only [hu]
  refine ⟨n,h₂,h₃,t,ht,?_,?_,he,hr⟩
  · unfold t
    rw [← NNReal.coe_le_coe,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_div,
      le_div_iff₀ (by positivity)]
    have hs : ((N:ℝ)^α)^2 ≤ N := by
      rw [sq,← rpow_add (zero_lt_one.trans_le h)]
      exact (rpow_le_rpow_of_exponent_le h (by linarith only [hα'] : α+α ≤ 1)).trans_eq
        (rpow_one _)
    push_cast
    linarith only [hs,mul_le_mul_of_nonneg_right hT (zero_le_one.trans h₁),
      mul_le_mul_of_nonneg_left h₃ T.coe_nonneg]
  · have hn' : (1:ℝ≥0) ≤ n := by exact_mod_cast hn
    exact (div_le_self (by positivity : 0 ≤ N/3) hn').trans
      (div_le_self (by positivity) (by norm_num))

theorem meeting_width (ht : 0 < t) (htN : t ≤ N) (hR : (N:ℝ)/t = 3*n)
    (hC : 0 < C) (hd : 0 < d) (hn : (n:ℝ) ≤ 2*X) (hX : 12*C ≤ d*X)
    (hY : X^2 ≤ Y) (hy : 0 < Y) :
    C/Y * spatialWidth N ≤ d*spatialWidth t/2 ∧ n*(C/Y) ≤ 2*C/X := by
  have hx : 0 < X := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hX) hd.le
  have hw : spatialWidth N ≤ 3*n*spatialWidth t := by
    have hw := (spatialWidth_ratio ht htN).1
    have ht' := NNReal.coe_pos.mpr ht
    have hN := NNReal.coe_pos.mpr (ht.trans_le htN)
    rw [div_le_div_iff₀ hN (spatialWidth_pos (ht.trans_le htN))] at hw
    rw [← hR,div_mul_eq_mul_div,le_div_iff₀ ht']
    linarith only [hw]
  have hs := (mul_le_mul_of_nonneg_right hX hx.le).trans
    (show d*X*X ≤ d*Y by rw [mul_assoc,← sq]; exact mul_le_mul_of_nonneg_left hY hd.le)
  constructor
  · rw [div_mul_eq_mul_div,div_le_div_iff₀ hy (by norm_num : (0:ℝ) < 2)]
    have hh : 6*C*n ≤ d*Y := by
      linarith only [hs,mul_le_mul_of_nonneg_left hn hC.le]
    linarith only [mul_le_mul_of_nonneg_left hw hC.le,
      mul_le_mul_of_nonneg_right hh (spatialWidth_pos ht).le]
  · rw [← mul_div_assoc,div_le_div_iff₀ hy hx]
    linarith only [mul_le_mul_of_nonneg_right hn (mul_pos hC hx).le,
      mul_le_mul_of_nonneg_left hY hC.le]

theorem meeting_tilt (hR : (N:ℝ)/t = 3*n) (hg : 0 < γ) (hc : 0 < c)
    (hu : 0 < U) (hn : U^2 ≤ (n:ℝ)^γ) (hU : 48*q ≤ c*U)
    (hb : ((N:ℝ)/t)^γ * beta N ≤ 4*((N:ℝ)/t)*beta t) :
    q/beta t*(2*(U*beta N)) - n*c ≤ -(c/2)*n := by
  rw [hR] at hb
  have h₁ := hn.trans (rpow_le_rpow (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (n:ℝ) ≤ 3*n) hg.le)
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (beta_pos N).le).trans hb
  have h₃ : 48*q*U*beta N ≤ c*(4*(3*n)*beta t) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h₂ hc.le)
    linarith only [mul_le_mul_of_nonneg_right hU (mul_pos hu (beta_pos N)).le]
  apply sub_le_iff_le_add.mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ (beta_pos t)]
  linarith only [h₃]

theorem merge_panels {m : ℕ} {G : ℝ}
    (hN : 0 < N) (hx : 0 < X) (hX : X ≤ N) (hL : 0 < L)
    (hu : (N:ℝ)^2 ≤ U^m) (h : exp G ≤ 1/(N:ℝ)^2) :
    2*(exp (-(N:ℝ))+L*N/U^m) + 21*N*exp G ≤ (2*(1+L)+21)/X := by
  have hn := NNReal.coe_pos.mpr hN
  have he : exp (-(N:ℝ)) ≤ 1/N := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le hn ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have h₁ : L*N/U^m ≤ L/N := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hu).trans
    exact le_of_eq (by field_simp)
  have h₂ : 21*N*exp G ≤ 21/N := by
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 21*(N:ℝ))).trans
    exact le_of_eq (by field_simp)
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) hx hX)
  rw [add_div,mul_div_assoc (2:ℝ),add_div]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add he h₁) (by norm_num)) h₂

end Meeting

end Response

end
end KPZ
