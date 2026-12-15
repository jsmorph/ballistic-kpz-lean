module

public import KPZ.Comparison.Shape.Shift

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {N l m : ℕ} {n : ℝ≥0} {a d e u : ℝ}
  {S : Set ℝ} {f g : ℝ} {o : ℤ}

theorem max_cost (hw : WindowTail) (hq : Cone q) (hC : 0 < C) (hp : 0 < p) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ n t : ℝ≥0, 1 ≤ n → 1 ≤ t → (t:ℝ) ≤ 2*n →
      ∀ a : ℝ, 0 < a → a ≤ t → ∀ x y r : ℝ, 1 ≤ r →
      C*max (weight n t x r) (weight n t y r)^p*beta t ≤
        ε*bill q a (y-x)+D*min (weight n t x r) (weight n t y r)^p*beta t := by
  obtain ⟨A,hA,ha⟩ := log_site hw hq
  obtain ⟨D,hD,hd⟩ := log_power_absorb hC hp he
  have hA' := zero_lt_one.trans_le hA
  refine ⟨ε+D*A^p,by positivity,?_⟩
  intro n t hn ht ht' a ha' h x y r hr
  let R := min (weight n t x r) (weight n t y r)
  let B := max (weight n t x r) (weight n t y r)
  let U := 1+bill q a (y-x)/beta t
  have hn' := zero_lt_one.trans_le hn
  have hR : 1 ≤ R := le_min (hr.trans (weight_ge hn' _ _ _)) (hr.trans (weight_ge hn' _ _ _))
  have hR' := zero_lt_one.trans_le hR
  have hB : 1 ≤ B := (hr.trans (weight_ge hn' _ _ _)).trans (le_max_left _ _)
  have hb := beta_pos t
  have hu : 1 ≤ U := le_add_of_nonneg_right (div_nonneg (hq.bill_nonneg ha'.le _) hb.le)
  have h₁ := Real.rpow_le_rpow (zero_le_one.trans hB) (ha n t hn ht ht' a ha' h x y r hr) hp.le
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hC.le).trans
    (hd U (A*R) hu (one_le_mul_of_one_le_of_one_le hA hR))
  rw [mul_rpow hA'.le hR'.le] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ hb.le
  have h₄ : U*beta t = beta t+bill q a (y-x) := by unfold U; rw [add_mul,one_mul,div_mul_cancel₀ _ hb.ne']
  change C*B^p*beta t ≤ ε*bill q a (y-x)+(ε+D*A^p)*R^p*beta t
  linarith only [h₃,congrArg (ε*·) h₄,le_mul_of_one_le_right
    (mul_pos he hb).le (one_le_rpow hR hp.le)]

theorem max_length (hw : WindowTail) (hq : Cone q) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n t : ℝ≥0, 1 ≤ n → 1 ≤ t → (t:ℝ) ≤ 2*n →
      ∀ a : ℝ, 0 < a → a ≤ t → ∀ x y r : ℝ, 1 ≤ r → |y-x| ≤ q*a →
      D*min (weight n t x r) (weight n t y r) ≤ a →
      C*max (weight n t x r) (weight n t y r) ≤ a := by
  let η := 1/(2*(1+incline q))
  have h₀ := hq.incline_nonneg
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D,hD,hd⟩ := max_cost hw hq hC zero_lt_one hη
  refine ⟨2*D,by positivity,?_⟩
  intro n t hn ht ht' a ha ha' x y r hr hz hs
  have h₁ := hd n t hn ht ht' a ha ha' x y r hr
  rw [rpow_one,rpow_one] at h₁
  have h₂ := (hq.bill_upper ha (y-x)).trans
    (mul_le_mul_of_nonneg_left (hz.trans (mul_le_of_le_one_left ha.le hq.lt.le)) h₀)
  have h₃ : η*(incline q*a) ≤ a/2 := by
    rw [show η*(incline q*a) = (incline q*a)/(2*(1+incline q)) by unfold η; ring]
    rw [div_le_iff₀ (by positivity)]
    linarith only [ha]
  have h₄ := (mul_le_mul_of_nonneg_left h₂ hη.le).trans h₃
  apply le_of_mul_le_mul_right _ (beta_pos t)
  linarith only [h₁,h₄,mul_le_mul_of_nonneg_right hs (beta_pos t).le,
    le_mul_of_one_le_right ha.le (beta_one_le t)]

end
end KPZ.Comparison.Shape
