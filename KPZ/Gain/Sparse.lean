module

public import KPZ.Gain.Rows

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open scoped BigOperators

variable {n : ℕ} {K T : Type*} [Fintype T]
variable {X : Coord n K → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} {F : T → (∀ i, X i) → ℝ}
  {J a C L u d : ℝ}
variable [∀ i, IsProbabilityMeasure (μ i)]

theorem single_cost {δ : ℝ} (h : SmallChanges μ F a C u) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hδ : ∀ k : Fin n → K, (∑ i, hit μ F (i,k i)) ≤ δ*n) (k : Fin n → K) :
    (∑ i, cost μ F (single k i)) ≤ (a+C*δ)*n := by
  refine (h _ (single_within k)).trans ?_
  rw [add_mul, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun _ _ => chance_anti hu).trans (hδ k)) hC)

variable [Fintype K] [DecidableEq K]

theorem block_cost [Nonempty K] (hm : ∀ m, Measurable (F m))
    (hf : ∀ m, MemLp (F m) 2 (Measure.infinitePi μ)) (hJ : 0 ≤ J)
    (h : ∀ k : Fin n → K, (∑ i, cost μ F (single k i)) ≤ d*n) :
    ∑ b ∈ (busy (hit μ F) J)ᶜ, blockChange μ b (across F)^2 ≤ J*(d*n) := by
  choose k hk using fun i : Fin n => Finite.exists_max
    (fun l : K => cost μ F {Sum.inl (i,l)})
  apply le_trans _ (mul_le_mul_of_nonneg_left (h k) hJ)
  rw [busy,Finset.compl_filter,Finset.sum_filter,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases le_or_gt (∑ l, hit μ F (i,l)) J with hi|hi
  · simp only [not_lt.mpr hi,not_false_eq_true,ite_true]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (cost_nonneg μ F (single k i)))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    exact (first_square μ hm hf {Sum.inl (i,l)}).trans
      (mul_le_mul_of_nonneg_left (hk i l) (chance_nonneg _ _ _ _))
  · simp only [hi,not_true_eq_false,ite_false,Finset.sum_const_zero]
    exact mul_nonneg hJ (cost_nonneg _ _ _)

theorem discard {p w : Fin n × K → ℝ} (hp : ∀ b, 0 ≤ p b)
    (hw : ∀ b, 0 ≤ w b) (hr : ∀ i, (∑ k, w (i,k)) ≤ 1)
    (hJ : 0 < J) (h : ∑ b, p b ≤ C*n) (t : Finset (Fin n × K)) :
    ∑ b ∈ busy p J ∪ t, w b ≤ C/J*n + ∑ b ∈ t, w b := by
  have hx : ∑ b ∈ busy p J, w b ≤ C/J*n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hJ,mul_comm]
    exact (busy_weight hp hr hJ).trans h
  refine le_trans ?_ (add_le_add hx le_rfl)
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => hw b)

end
end KPZ.Gain
