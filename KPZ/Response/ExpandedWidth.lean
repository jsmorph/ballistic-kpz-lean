module

public import KPZ.Fields.Near

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Fields

private theorem iterate_angle {K T t : ℝ≥0} (hK : 1 ≤ K)
    (h : ∀ r, T ≤ r → 4*angularWidth r ≤ angularWidth (r/K)) (n : ℕ)
    (ht : T ≤ t/K^n) : 4^n * angularWidth t ≤ angularWidth (t/K^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ,← div_div,mul_assoc]
    rw [pow_succ,← div_div] at ht
    have hs := ht.trans (div_le_self (by positivity) hK)
    exact (mul_le_mul_of_nonneg_left (ih hs) (by norm_num)).trans (h _ hs)

/-- A power cost for displacements at most `C*u` widths. -/
theorem expanded_width (ha : AngularContraction) {C : ℝ} (hC : 1 ≤ C) :
    ∃ A p : ℝ, 0 < A ∧ 0 < p ∧ ∀ t : ℝ≥0, ∀ u : ℝ, 1 ≤ u → A*u^p ≤ t →
      ∀ x : ℝ, |x| ≤ C*u*spatialWidth t →
        |x/t| ≤ 1/2 ∧ t*loss (x/t) ≤ A*u^p*beta t := by
  obtain ⟨K,hK,h⟩ := ha
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and h)
  have hK' := zero_lt_one.trans_le hK
  have hT' := (hT T le_rfl).1
  have hT₀ : (1:ℝ) ≤ T := by exact_mod_cast hT'
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (K:ℝ) (by norm_num : (1:ℝ) < 2)
  have hp' : 0 < p := Nat.pos_of_ne_zero fun he => by
    rw [he,pow_zero] at hp
    exact hp.not_ge (by exact_mod_cast hK)
  refine ⟨T*(4*C)^p,p,by positivity,by positivity,?_⟩
  intro t u hu hs x hx
  rw [rpow_natCast] at hs ⊢
  have hu' := zero_lt_one.trans_le hu
  have ht : 0 < (t:ℝ) := lt_of_lt_of_le (by positivity) hs
  have ht' := NNReal.coe_pos.mp ht
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (show 1 ≤ 2*C*u by
    nlinarith [one_le_mul_of_one_le_of_one_le hC hu]) (by norm_num : (1:ℝ) < 2)
  let n := j+1
  have h₁ : (K:ℝ)^n ≤ (4*C)^p * u^p := by
    apply (pow_le_pow_left₀ (NNReal.coe_nonneg K) hp.le n).trans
    rw [← pow_mul,mul_comm p,pow_mul,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [show n = j+1 from rfl,pow_succ]
    linarith
  have h₂ : T ≤ t/K^n := by
    rw [le_div_iff₀ (by positivity),← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_pow]
    exact (mul_le_mul_of_nonneg_left h₁ T.coe_nonneg).trans (by rwa [← mul_assoc])
  have hr := div_pos ht' (pow_pos hK' n)
  have h₃ : 2*|x/t| ≤ angularWidth (t/K^n) := by
    apply le_trans _ (iterate_angle hK (fun r hr => (hT r hr).2) _ h₂)
    have h₄ : 2*C*u ≤ 4^n := hj'.le.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    rw [abs_div,abs_of_pos ht,← mul_div_assoc,div_le_iff₀ ht]
    unfold spatialWidth at hx
    linarith [mul_le_mul_of_nonneg_right h₄ (mul_pos ht (angularWidth_pos ht')).le]
  have hu₁ := angularWidth_le_one hr
  have h₄ : |x/t| ≤ angularWidth (t/K^n) := by linarith [abs_nonneg (x/(t:ℝ))]
  refine ⟨by linarith,?_⟩
  have h₅ := (loss_mono ⟨abs_nonneg _,h₄.trans hu₁⟩
    (width_mem (beta_div_pos hr).le) h₄).trans (loss_width_le (beta_div_pos hr).le)
  rw [loss_abs,NNReal.coe_div,NNReal.coe_pow] at h₅
  apply (mul_le_mul_of_nonneg_left h₅ ht.le).trans
  have hk := NNReal.coe_pos.mpr hK'
  have he : (K:ℝ)^n ≤ T*(4*C)^p*u^p := h₁.trans (by
    rw [mul_assoc (T:ℝ)]
    exact le_mul_of_one_le_left (by positivity) hT₀)
  calc
    _ = (K:ℝ)^n * beta (t/K^n) := by field_simp
    _ ≤ _ := mul_le_mul he (beta_mono hr (div_le_self ht'.le (one_le_pow₀ hK)))
      (beta_pos _).le (by positivity)

end Response

end
end KPZ
