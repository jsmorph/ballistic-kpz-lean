module

public import KPZ.Comparison.Motion.Slab

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}

def costScale (n t : ℝ≥0) (r p : ℝ) := bracket n t r ^ p * beta t

theorem beta_twice (hn : 0 < n) (ht : 0 < t) (h : t ≤ 2*n) : beta t ≤ 2*beta n :=
  (beta_mono ht h).trans (by simpa using beta_scale_upper hn (by norm_num : (1:ℝ≥0) ≤ 2))

theorem cost_scale_bound (hg : BetaGrowth) (hp : 0 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ n t : ℝ≥0, 1 ≤ n → 1 ≤ t → t ≤ 2*n → ∀ r : ℝ, 1 ≤ r →
      costScale n t r p ≤ D*r^p*beta n := by
  obtain ⟨c,η,hc,hη,h⟩ := error_decay hg hp
  refine ⟨c*4^p*2,by positivity,?_⟩
  intro n t hn ht ht' r hr
  have hn₀ := zero_lt_one.trans_le hn
  have ht₀ := zero_lt_one.trans_le ht
  have hT : 0 < 2*n := by positivity
  have hr' := zero_lt_one.trans_le hr
  have hb := beta_pos t
  have hb' := beta_pos n
  have h₁ : costScale n t r p ≤ errorScale n t 0 r p := by
    have h₀ : bracket n t r ≤ Shape.weight n t 0 r :=
      le_add_of_nonneg_right (log_two_add (by simp))
    have hbr := hr'.trans_le (bracket_ge n t r)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbr.le h₀ hp.le) hb.le
  have h₂ := h n t (2*n) hn₀ ht ht' 0 r hr
  have h₃ : ((↑(2*n : ℝ≥0):ℝ)/t)^(-η) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      ((one_le_div (NNReal.coe_pos.mpr ht₀)).mpr ht') (neg_nonpos.mpr hη.le)
  have h₄ : Shape.weight n (2*n) 0 r ≤ 4*r := by
    have h₀ := weight_mono hn₀ hn₀ (le_mul_of_one_le_left hn₀.le
      (by norm_num : (1:ℝ≥0) ≤ 2)) 0 r
    apply h₀.trans
    rw [Shape.weight,div_self (NNReal.coe_pos.mpr hn₀).ne',abs_zero,zero_div,add_zero]
    linarith only [hr,log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)+1),
      log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have h₅ : errorScale n (2*n) 0 r p ≤ (4*r)^p*(2*beta n) :=
    mul_le_mul (Real.rpow_le_rpow (hr'.trans_le (weight_ge hn₀ _ _ _)).le h₄ hp.le)
      (beta_twice hn₀ hT le_rfl) (beta_pos _).le (by positivity)
  have he := (zero_lt_one.trans_le (error_one hn₀ hr hp.le (2*n) 0))
  refine h₁.trans (h₂.trans ((mul_le_of_le_one_right (mul_pos hc he).le h₃).trans
    ((mul_le_mul_of_nonneg_left h₅ hc.le).trans_eq ?_)))
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr'.le]
  ring

theorem width_scale (hn : 0 < n) (ht : 0 < t) (h : t ≤ 2*n) :
    beta n / spatialWidth n ≤ 2*(beta t/spatialWidth t) := by
  have hw := spatialWidth_pos hn
  have hw' := spatialWidth_pos ht
  have hb := beta_pos n
  have hb' := beta_pos t
  rw [← mul_div_assoc,div_le_div_iff₀ hw hw']
  rcases le_total t n with hs|hs
  · have hh := (div_le_div_iff₀ hw hb).mp (spatialWidth_ratio ht hs).2
    linarith only [hh,mul_pos hw hb']
  have h₁ := width_double hn ht (by exact_mod_cast h)
  linarith only [mul_le_mul_of_nonneg_left h₁ hb.le,
    mul_le_mul_of_nonneg_right (beta_mono hn hs) hw.le]

theorem regional (hs : Slab S n a d) (hn : 0 < n) (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (h : Master q ε C p S n r ρ) (hi : Near n (D*r^P) i ∨ Near n (D*r^P) o) :
    Estimate q ε (duration a d) (C*((3+D+P)*bracket n (spanScale a d) r))
      (C*(3+D+P)^p*costScale n (spanScale a d) r p) i o (ρ (a,d)) := by
  have h₁ := hi.imp (fun hx => hx.weight_le hn hD hP hr (spanScale a d))
    (fun hx => hx.weight_le hn hD hP hr (spanScale a d))
  have h₂ := h hs.start hs.finish hs.left hs.time hs.right i o _ h₁
  rw [Real.mul_rpow (by positivity : 0 ≤ 3+D+P)
    (zero_le_one.trans (hr.trans (bracket_ge _ _ _)))] at h₂
  unfold costScale
  simpa only [mul_assoc] using h₂

end
end KPZ.Comparison.Motion
