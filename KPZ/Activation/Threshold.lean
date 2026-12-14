module

public import KPZ.Activation.Failures
public import KPZ.Trace.Level

@[expose] public section

namespace KPZ.Activation

open MeasureTheory ProbabilityTheory Set Penalty Road Local
open scoped Classical
noncomputable section

variable {Λ : ℕ} {S T : Set Point} {A B : Set Inputs} {q p : ℝ}
variable {k m : ℕ} {R : Fin k → Fin m → Set Point} {E : Fin k → Fin m → Set Inputs}
  {M δ : ℝ}

open Filter Real Topology

def exponent (k : ℕ) : ℝ := 1/(16*((k:ℝ)+1))

def threshold (r : ℝ) := r^(-(1/4:ℝ))

theorem exponent_pos (k : ℕ) : 0 < exponent k := by unfold exponent; positivity

theorem exponent_bound (k : ℕ) : 2 * exponent k * k ≤ 1/8 := by
  unfold exponent
  field_simp
  linarith

theorem threshold_pos {r : ℝ} (hr : 0 < r) : 0 < threshold r :=
  Real.rpow_pos_of_pos hr _

theorem threshold_small : Tendsto threshold atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by norm_num)

theorem power_hit {r a : ℝ} (hr : 1 ≤ r) (ha : 0 < a) (hM : 0 ≤ M)
    (hm : a*r^2 ≤ (m:ℝ)) (hp : (r^(-(1+exponent k)))^2 ≤ p) :
    (a/(1+M))^k * r^(-(1/8:ℝ)) ≤ ((m*p)/(1+M))^k := by
  have hr' : 0 < r := by linarith
  have he : r^2 * (r^(-(1+exponent k)))^2 = r^(-2*exponent k) := by
    rw [← Real.rpow_mul_natCast hr'.le, ← Real.rpow_natCast r 2, ← Real.rpow_add hr']
    congr 1
    push_cast
    ring
  have hx : a/(1+M) * r^(-2*exponent k) ≤ m*p/(1+M) := by
    rw [← he,div_mul_eq_mul_div,← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hm hp (sq_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hx k)
  rw [mul_pow,← Real.rpow_mul_natCast hr'.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr
    (by linarith only [exponent_bound k])) (by positivity)

theorem threshold_le (k : ℕ) {a : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∀ᶠ r : ℝ in atTop, ∀ (m : ℕ) (p : ℝ), a*r^2 ≤ (m:ℝ) →
      (r^(-(1+exponent k)))^2 ≤ p → threshold r ≤ ((m*p)/(1+M))^k/2 := by
  have ht := tendsto_rpow_neg_atTop (by norm_num : 0 < (1/8:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ),
    ht.eventually (ge_mem_nhds (by positivity : (0:ℝ) < (a/(1+M))^k/2))] with r hr hu m p hm hp
  have hr' : 0 < r := by linarith
  have he : threshold r = r^(-(1/8:ℝ)) * r^(-(1/8:ℝ)) := by
    rw [threshold,← Real.rpow_add hr']
    norm_num
  rw [he]
  apply (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hr'.le _)).trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (power_hit hr ha hM hm hp) (by norm_num)

theorem threshold_sq {r : ℝ} (hr : 0 < r) : threshold r ^ 2 * √r = 1 := by
  rw [threshold,← Real.rpow_mul_natCast hr.le,Real.sqrt_eq_rpow,← Real.rpow_add hr]
  norm_num

theorem threshold_conditional {k : ℕ} (hk : 0 < k) {a η : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℝ in atTop, ∀ {Λ m : ℕ} {S A}
      {R : Fin k → Fin m → Set Point} {E : Fin k → Fin m → Set Inputs} {p : ℝ},
      Squares Λ S R E p → MeasurableSet A →
      a*r^2 ≤ (m:ℝ) → m*p ≤ M → (r^(-(1+exponent k)))^2 ≤ p →
      (∀ v, (inputs Λ).real (chosen E v ∩ Aᶜ) ≤ ((k:ℝ)+1)*δ*p^k) →
      (inputs Λ).real (low Λ S A (threshold r)) ≤ η := by
  let δ := η/(2*((k:ℝ)+1)*(1+M)^k)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),threshold_le k ha hM] with r hr ht
    Λ m S A R E p h hA hm hb hp he
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hm' : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hm)
  have hu : p ≤ 1 := by
    rw [← h.prob ⟨0,hk⟩ ⟨0,hm'⟩]
    exact measureReal_le_one
  refine (h.conditional hA hp' hu hm' hb (by positivity) (ht m p hm hp) he).trans_eq ?_
  unfold δ
  field_simp

end
end KPZ.Activation
