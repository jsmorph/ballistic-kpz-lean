module

public import KPZ.Comparison.Marked

@[expose] public section

namespace KPZ.Comparison

open MeasureTheory Real Penalty
noncomputable section

variable {S : Finset Point} {n : ℕ} {a T : ℝ} {ν : Measure (Level n)}

theorem field_nonneg (v : S → Level n) (y : Point) : 0 ≤ field v y := by
  unfold field
  split
  · exact (weight_le _).1
  exact le_rfl

theorem field_zero (v : S → Level 0) : field v = 0 := by
  funext z
  simp [field,weight]

theorem Layers.log_bound (h : Layers n T ν) (ht : T ≤ 1) (ha : 1 ≤ a)
    (m : ℕ) (S : Finset Point) (z : Point) {f : Point → ℝ} (hf : 0 ≤ f) :
    ∫ x, log (partition 1 (a+T) (activity 1 (f ⊔ field x)) m S z) ∂copies S ν ≤
      2^n * log (partition (2^n) a (activity (2^n) f) m S z) + (2^n-1) := by
  induction h generalizing a f with
  | zero μ =>
    simp [field_zero,sup_eq_left.mpr hf]
  | @next n T ν ρ s μ _ _ _ h hs hp hm ih =>
    have ht' : T ≤ 1 := by linarith [sq_nonneg s]
    have hs' : s ≤ 1 := by nlinarith [h.nonneg]
    have ha' : 1 ≤ a+s^2 := by linarith [sq_nonneg s]
    have hw : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    rw [layer_integral hm]
    simp_rw [addLayer_field,← sup_assoc,show a+(T+s^2) = a+s^2+T by ring]
    have hh (v : S → Bool) := ih ht' ha' (f := f ⊔ high (2^n) v) (hf.trans le_sup_left)
    apply (integral_mono Integrable.of_finite Integrable.of_finite hh).trans
    rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,
      integral_const,probReal_univ,one_smul,pow_succ' (2:ℝ) n]
    linarith only [mul_le_mul_of_nonneg_left (log_marked ha hw hs hs' hp f m S z)
      (show (0:ℝ) ≤ 2^n by positivity)]

theorem Layers.partition_bound (h : Layers n T ν) (ht : T ≤ 1) (m : ℕ) (S : Finset Point) (z : Point) :
    ∫ x, log (partition 1 (1+T) (activity 1 (field x)) m S z) ∂copies S ν ≤
      2^n-1 := by
  have h₀ (x : S → Level n) : 0 ⊔ field x = field x :=
    sup_eq_right.mpr (field_nonneg x)
  have he : ∀ y ∈ S, activity (2^n) 0 y = 0 := by simp [activity]
  simpa only [h₀,partition_zero he,log_one,mul_zero,zero_add] using
    h.log_bound ht le_rfl m S z (f := 0) le_rfl

end
end KPZ.Comparison
