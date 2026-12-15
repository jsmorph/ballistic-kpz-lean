module

public import KPZ.Gain.Sparse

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
variable [Fintype K] [DecidableEq K] [Nonempty K] [Nonempty T]
  [∀ b, Fintype (X (.inl b))] [∀ b, MeasurableSingletonClass (X (.inl b))]
  {w : Fin n × K → ℝ} {α δ k d' D v ε R : ℝ}

theorem priced_estimate (hm : ∀ m, Measurable (F m))
    (hf : ∀ m, MemLp (F m) 2 (Measure.infinitePi μ))
    (hα : 0 < α) (hα' : α ≤ 1)
    (ha : ∀ b (x : X (.inl b)), μ (.inl b) {x} = 0 ∨ ENNReal.ofReal α ≤ μ (.inl b) {x})
    (hw : ∀ b, 0 ≤ w b) (hr : ∀ i, (∑ l, w (i,l)) ≤ 1)
    (hJ : 0 < J) (hL : 0 < L) (hD : 0 < D) (hv : 0 ≤ v)
    (hA : ε + L*(δ + C/J) ≤ a) (hd : J*(d'+D*R) ≤ d)
    (h₁ : SmallChanges μ F ε L u) (h₂ : SmallChanges μ F d' D v)
    (h₃ : ∑ b, hit μ F b ≤ C*n)
    (h₄ : ∀ f : Fin n → K, (∑ i, hit μ F (i,f i)) ≤ R*n)
    (h₅ : ∀ t, (∑ i, chance μ F (rowMask t i) u) ≤ δ*n + ∑ b ∈ t, w b)
    (hk : 0 < k) :
    variance (across F) (Measure.infinitePi μ) ≤
      2 * (a * n + (exp k * (4 * (d * n)) + (4 / α) * (2 * L * n) / k)) := by
  let s := busy (hit μ F) J
  have hb : ∑ b ∈ sᶜ, blockChange μ b (across F)^2 ≤ d*n :=
    (block_cost hm hf hJ.le (single_cost h₂ hD.le hv h₄)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd (by positivity))
  have hx (t : Finset (Fin n × K)) :
      ∑ i, rowChange μ row (s ∪ t) (across F) i ≤ a*n + L*∑ b ∈ t, w b := by
    have hs := discard (fun _ => chance_nonneg _ _ _ _) hw hr hJ h₃ t
    have ht := (h₅ (s ∪ t)).trans (add_le_add le_rfl hs)
    refine (Finset.sum_le_sum fun i _ => across_cost hf (rowMask (s ∪ t) i)).trans
      ((h₁ _ (rowMask_within _)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left ht hL.le, mul_le_mul_of_nonneg_right hA
      (Nat.cast_nonneg (α:=ℝ) n)]
  apply (product_estimate μ row (measurable_across hm) (across_square hf) w hw s
    hL hα hα' hk ha hb hx).trans
  have := weight_sum hr
  gcongr

end
end KPZ.Gain
