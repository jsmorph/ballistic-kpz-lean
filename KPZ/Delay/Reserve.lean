module

public import KPZ.Delay.Telescope

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {M U H L : ℕ} {d : ℤ}

def reserve (M : ℕ) (d : ℤ) (U L : ℕ) (E : Prop) (r : History) :=
  bit (E ∧ Grade d U (old M r)) -
  2 * cost L * ∑ z ∈ window 0 U, bit (E ∧ Pay M d (half z) r)

def value (M : ℕ) (d : ℤ) (U L : ℕ) (p q : History) :=
  reserve M d U L (Contact d (old M p) (old M q)) (p ++ q)

theorem value_abs (M : ℕ) (d : ℤ) (U L : ℕ) (p q : History) :
    |value M d U L p q| ≤ 1 + 2*cost L*(window 0 U).card := by
  unfold value reserve
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (show 0 < 2*cost L from by have := cost_pos L; positivity)]
  refine add_le_add (bit_abs _) (mul_le_mul_of_nonneg_left ?_ (by have := cost_pos L; positivity))
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_card_nsmul _ _ 1 (fun _ _ => bit_abs _)).trans_eq (by simp)

theorem reserve_integral {μ : Measure History} [IsFiniteMeasure μ] (M : ℕ) (d : ℤ) (U L : ℕ)
    (E : History → Prop) (r : History → History) :
    (∫ x, reserve M d U L (E x) (r x) ∂μ) =
      μ.real {x | E x ∧ Grade d U (old M (r x))} -
      2*cost L * ∑ z ∈ window 0 U, μ.real {x | E x ∧ Pay M d (half z) (r x)} := by
  have hi (z : ℤ) : Integrable (fun x => bit (E x ∧ Pay M d (half z) (r x))) μ :=
    bit_integrable _
  unfold reserve
  rw [integral_sub (bit_integrable _) ((integrable_finsetSum _ (fun z _ => hi z)).const_mul _),
    integral_const_mul,integral_finsetSum _ (fun z _ => hi z),bit_integral]
  simp_rw [bit_integral]

theorem reserve_zero {E : Prop} (h : ¬ E) (M : ℕ) (d : ℤ) (U L : ℕ) (r : History) :
    reserve M d U L E r = 0 := by simp [reserve,h,bit]

theorem value_step (M : ℕ) (d : ℤ) (U L : ℕ) (p w q : History) :
    value M d U L (p ++ w) q - value M d U L p (w ++ q) =
      reserve M d U L (Changes M d p w q) (p ++ (w ++ q)) := by
  simp only [value,Changes,Change,old_append,List.append_assoc]
  by_cases h : Contact d (old M p) (old M w ++ old M q)
  · simp only [h,h.forward,not_true_eq_false,false_and,sub_self,reserve_zero not_false]
  · simp only [h,not_false_eq_true,true_and,reserve_zero not_false,sub_zero]

def Terminal (d : ℤ) (U : ℕ) := {r : History | Contact d r [] ∧ Grade d U r}

theorem terminal_le (hd : 0 < d) (hM : U + H ≤ M) (T L : ℕ) :
    (historyLaw (window 0 M) T).real (Terminal d U) ≤
      T * (historyLaw (window 0 M) 1).real (Trouble U H L) +
        2 * cost L * ∑ z ∈ window 0 U, (historyLaw (extended M) T).real {r | Pay M d (half z) r} := by
  have hstep (p q : History) : (∫ w, value M d U L (p ++ w) q - value M d U L p (w ++ q)
      ∂historyLaw (extended M) 1) ≤ (historyLaw (window 0 M) 1).real (Trouble U H L) := by
    simp_rw [value_step]
    rw [reserve_integral]
    exact sub_le_iff_le_add.mpr (price_bound hd hM p q L)
  have he := telescope (value_abs M d U L) hstep T [] []
  have h₀ (w : History) : value M d U L [] w = 0 :=
    reserve_zero (Contact.start hd _) _ _ _ _ _
  simp only [h₀,List.nil_append,List.append_nil,sub_zero] at he
  unfold value at he
  simp only [List.append_nil] at he
  rw [reserve_integral] at he
  rw [← (old_law M T).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  refine (sub_le_iff_le_add.mp he).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_)
    (by have := cost_pos L; positivity)
  exact measureReal_mono fun _ h => h.2

end
end KPZ.Delay
