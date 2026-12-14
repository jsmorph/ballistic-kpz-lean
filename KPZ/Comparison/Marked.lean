module

public import KPZ.Comparison.Activity

@[expose] public section

namespace KPZ.Comparison

open MeasureTheory Real Penalty
noncomputable section

variable {w a : ℝ} {S T U : Finset Point} {ρ : Measure Bool} [IsProbabilityMeasure ρ]

theorem partition_gate (ρ : Measure Bool) [IsProbabilityMeasure ρ] (hw : 0 < w)
    (f : Point → ℝ) (a : ℝ) (m : ℕ) (z : Point) (hs : S ⊆ U) (ht : T ⊆ U)
    (hd : Disjoint S T) :
    ∫ v, gate T v * partition w a (activity w (f ⊔ high w v)) m S z ∂copies U ρ ≤
      ρ.real {true} ^ T.card *
        partition w a (fun y => activity w f y + ρ.real {true}*exp 2) m S z := by
  induction m generalizing S T z with
  | zero => simp only [partition,mul_one,gate_mean ρ ht,le_refl]
  | succ m ih =>
    let P (v : U → Bool) := partition w a (activity w (f ⊔ high w v)) m
    let Q := partition w a (fun y => activity w f y + ρ.real {true}*exp 2) m
    have h (y : Point) (hy : y ∈ S) :
        (∫ v, gate T v * (kernel w a z y * activity w (f ⊔ high w v) y *
          P v (S.erase y) y) ∂copies U ρ) ≤
        ρ.real {true} ^ T.card * (kernel w a z y * (activity w f y + ρ.real {true}*exp 2)
          * Q (S.erase y) y) := by
      have hy' : y ∉ T := Finset.disjoint_left.mp hd hy
      have h₁ := ih y ((Finset.erase_subset y S).trans hs) ht
        (hd.mono_left (Finset.erase_subset y S))
      have h₂ := ih y ((Finset.erase_subset y S).trans hs)
        (Finset.insert_subset (hs hy) ht)
        (Finset.disjoint_insert_right.mpr
          ⟨Finset.notMem_erase _ _,hd.mono_left (Finset.erase_subset y S)⟩)
      rw [Finset.card_insert_of_notMem hy',pow_succ] at h₂
      have hg (v : U → Bool) :
          gate T v * (kernel w a z y * activity w (f ⊔ high w v) y *
            P v (S.erase y) y) ≤
          kernel w a z y * (activity w f y * (gate T v * P v (S.erase y) y) +
            exp 2 * (gate (insert y T) v * P v (S.erase y) y)) := by
        have hp : 0 ≤ P v (S.erase y) y := (partition_pos (activity_nonneg _ _) _ _ _ _ _).le
        linarith only [mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (gate_step hw f y T v) hp) (kernel_pos w a z y).le]
      apply (integral_mono Integrable.of_finite Integrable.of_finite hg).trans
      rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul,integral_const_mul]
      apply (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h₁ (activity_nonneg w f y))
        (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)) (kernel_pos w a z y).le).trans
      unfold Q
      exact le_of_eq (by ring)
    simp only [mul_add] at h
    simp only [partition,mul_add,mul_one,Finset.mul_sum]
    rw [integral_add Integrable.of_finite Integrable.of_finite,gate_mean ρ ht,
      integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    exact add_le_add le_rfl (Finset.sum_le_sum h)

theorem partition_marked {s : ℝ} (ha : 1 ≤ a) (hw : 1 ≤ w) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : s^3 = 8192*ρ.real {true}*w^2) (f : Point → ℝ) (m : ℕ) (S : Finset Point)
    (z : Point) :
    ∫ v, partition w (a+s^2) (activity w (f ⊔ high w v)) m S z ∂copies S ρ ≤
      2 * partition (2*w) a (activity (2*w) f) m S z ^ 2 := by
  have he := partition_gate ρ (by linarith : 0 < w) f (a+s^2) m z
    (Finset.Subset.refl S) (Finset.empty_subset S) (by simp)
  simp only [gate_empty,one_mul,Finset.card_empty,pow_zero] at he
  apply he.trans
  apply (partition_refine ha hw hs hs' hp measureReal_nonneg
    (activity_nonneg w f) m S z).trans
  exact mul_le_mul_of_nonneg_left (partition_square
    (fun y => mul_nonneg (by norm_num) (activity_nonneg w f y))
    (activity_nonneg (2*w) f) (activity_square w f) w a m S z) (by norm_num)

theorem log_marked {s : ℝ} (ha : 1 ≤ a) (hw : 1 ≤ w) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : s^3 = 8192*ρ.real {true}*w^2) (f : Point → ℝ) (m : ℕ) (S : Finset Point)
    (z : Point) :
    ∫ v, log (partition w (a+s^2) (activity w (f ⊔ high w v)) m S z) ∂copies S ρ ≤
      1 + 2 * log (partition (2*w) a (activity (2*w) f) m S z) := by
  let P (v : S → Bool) := partition w (a+s^2) (activity w (f ⊔ high w v)) m S z
  let Q := partition (2*w) a (activity (2*w) f) m S z
  have hq : 0 < Q := partition_pos (activity_nonneg _ _) _ _ _ _ _
  have he (v : S → Bool) : log (P v) - 2*log Q ≤ P v / (2*Q^2) := by
    have hv : 0 < P v := partition_pos (activity_nonneg _ _) _ _ _ _ _
    have h := log_le_sub_one_of_pos (div_pos hv (by positivity : 0 < 2*Q^2))
    rw [log_div hv.ne' (by positivity),log_mul (by norm_num) (by positivity),log_pow] at h
    norm_num at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := integral_mono (μ := copies S ρ) Integrable.of_finite Integrable.of_finite he
  rw [integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_div] at hh
  have hb : ∫ v, P v ∂copies S ρ ≤ 2*Q^2 := partition_marked ha hw hs hs' hp f m S z
  have hx := hh.trans ((div_le_one (by positivity)).mpr hb)
  change (∫ v, log (P v) ∂copies S ρ) ≤ 1 + 2 * log Q
  linarith

end
end KPZ.Comparison
