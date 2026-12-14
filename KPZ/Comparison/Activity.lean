module

public import KPZ.Comparison.Refinement
public import KPZ.Comparison.Gain

@[expose] public section

namespace KPZ.Comparison

open MeasureTheory Real Penalty
noncomputable section

variable {w a : ℝ} {S U : Finset Point} {n : ℕ} {ρ : Measure Bool}

def activity (w : ℝ) (f : Point → ℝ) (y : Point) :=
  if 0 < f y then exp (1+f y/w) else 0

theorem activity_nonneg (w : ℝ) (f : Point → ℝ) (y : Point) :
    0 ≤ activity w f y := by
  unfold activity
  split <;> positivity

theorem activity_square (w : ℝ) (f : Point → ℝ) (y : Point) :
    2 * activity w f y ≤ activity (2*w) f y ^ 2 := by
  unfold activity
  split
  · rw [sq,← exp_add,show 1 + f y/(2*w) + (1 + f y/(2*w)) = 1+(1+f y/w) by ring,
      exp_add 1 (1+f y/w)]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (exp_pos _).le
  norm_num

def high (w : ℝ) (v : U → Bool) (y : Point) :=
  if flag v y then w else 0

theorem addLayer_field (v : U → Bool) (x : U → Level n) :
    field (addLayer v x) = high (2^n) v ⊔ field x := by
  funext y
  simp only [Pi.sup_apply,field,high,flag]
  by_cases hy : y ∈ U
  · simp only [hy,dite_true,addLayer,weight_raise]
    split
    · exact (max_eq_left (weight_le _).2).symm
    exact (max_eq_right (weight_le _).1).symm
  simp [hy]

def gate (S : Finset Point) (v : U → Bool) :=
  {b : U → Bool | ∀ y ∈ S, flag b y = true}.indicator (1 : (U → Bool) → ℝ) v

theorem gate_nonneg (S : Finset Point) (v : U → Bool) : 0 ≤ gate S v :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem gate_empty (v : U → Bool) : gate ∅ v = 1 := by simp [gate]

theorem gate_mean (ρ : Measure Bool) [IsProbabilityMeasure ρ] (h : S ⊆ U) :
    ∫ v, gate S v ∂copies U ρ = ρ.real {true} ^ S.card := by
  unfold gate
  rw [integral_indicator_one (.of_discrete),flag_probability ρ h]

theorem gate_step (hw : 0 < w) (f : Point → ℝ) (y : Point)
    (S : Finset Point) (v : U → Bool) :
    gate S v * activity w (f ⊔ high w v) y ≤
      activity w f y * gate S v + exp 2 * gate (insert y S) v := by
  rcases le_total (high w v y) (f y) with h|h
  · have he : activity w (f ⊔ high w v) y = activity w f y := by
      simp only [activity,Pi.sup_apply,sup_eq_left.mpr h]
    rw [he,mul_comm]
    exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (gate_nonneg _ _))
  have hh : (f ⊔ high w v) y = high w v y := sup_eq_right.mpr h
  apply le_add_of_nonneg_of_le (mul_nonneg (activity_nonneg _ _ _) (gate_nonneg _ _))
  unfold activity
  rw [hh,high]
  split
  next ht =>
    have he : gate (insert y S) v = gate S v := by
      simp only [gate,Set.indicator,Set.mem_ofPred_eq]
      split_ifs with hi hj hj
      · rfl
      · exact False.elim (hj fun x hx => hi x (Finset.mem_insert_of_mem hx))
      · exfalso
        apply hi
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ht
        exact hj x hx
      rfl
    rw [div_self hw.ne',show (1:ℝ)+1 = 2 by norm_num,he,mul_comm]
  rw [ite_eq_right (lt_irrefl _),mul_zero]
  exact mul_nonneg (exp_pos _).le (gate_nonneg _ _)

end
end KPZ.Comparison
