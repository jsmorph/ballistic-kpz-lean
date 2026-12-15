module

public import KPZ.Gain.Influence

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open CurvatureVariance.Infra.Entropy

variable {B H : Type*} {X : B ⊕ H → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

variable [Fintype B] [Fintype H] [∀ b, Fintype (X (.inl b))]
  [∀ b, MeasurableSingletonClass (X (.inl b))]
variable [DecidableEq B] {F : (∀ i, X i) → ℝ}

def blockChange (b : B) (F : (∀ i, X i) → ℝ) :=
  ∫ p, rise F {Sum.inl b} p ∂double μ

def rowChange {J : Type*} (r : B ⊕ H → J) (s : Finset B) (F : (∀ i, X i) → ℝ) (j : J) :=
  ∫ p, rise F (hide s ∩ r ⁻¹' {j}) p ^ 2 ∂double μ

theorem influence_budget (hm : Measurable F) (hf : MemLp F 2 (Measure.infinitePi μ))
    (s : Finset B) :
    influences (alphabet μ) (average μ s F) ≤
      4 * ∑ b ∈ sᶜ, blockChange μ b F ^ 2 := by
  unfold influences
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun b => b ∉ s)]
  · rw [Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    have h := influence_one μ hm hf s b
    rw [ite_eq_right (Finset.mem_compl.mp hb)] at h
    apply le_trans (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) h 2)
    rw [mul_pow]
    norm_num [blockChange]
  · intro b _ h hb
    have h₁ := influence_one μ hm hf s b
    rw [ite_eq_left hb] at h₁
    exact h (sq_eq_zero_iff.mpr (le_antisymm h₁ (integral_nonneg fun _ => abs_nonneg _)))

theorem product_estimate {J : Type*} [Fintype J] (r : B ⊕ H → J)
    (hm : Measurable F) (hf : MemLp F 2 (Measure.infinitePi μ))
    (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) (s : Finset B) {L α k A D : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hα' : α ≤ 1) (hk : 0 < k)
    (ha : ∀ b (x : X (.inl b)), μ (.inl b) {x} = 0 ∨ ENNReal.ofReal α ≤ μ (.inl b) {x})
    (hd : (∑ b ∈ sᶜ, blockChange μ b F ^ 2) ≤ D)
    (hl : ∀ t : Finset B, (∑ j, rowChange μ r (s ∪ t) F j) ≤ A + L * ∑ b ∈ t, w b) :
    variance F (Measure.infinitePi μ) ≤
      2 * (A + (exp k * (4 * D) + (4 / α) * (2 * L * ∑ b, w b) / k)) := by
  obtain ⟨t, ht, hv⟩ := erase_bound (alphabet μ) w hw (show 0 < 2 * L by positivity)
    hα hα' ha hk (average μ s F)
  rw [variance_average] at ht
  have hm₀ : (∅ : Set (B ⊕ H)) ⊆ hide s := Set.empty_subset _
  have h₀ := loss_mono hf hm₀
  simp only [loss, average_empty, sub_self, sub_nonneg] at h₀
  replace ht := ((le_div_iff₀ (by positivity : 0 < 2 * L)).mp ht).trans h₀
  rw [variance_erased μ (hf.integrable one_le_two)] at hv
  replace hv := hv.trans (add_le_add (mul_le_mul_of_nonneg_left
    ((influence_budget μ hm hf s).trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
    (exp_pos k).le) le_rfl)
  have h₁ := (loss_rows hm hf r (hide (s ∪ t))).trans (hl t)
  unfold loss at h₁
  linarith only [ht, hv, h₁]

end
end KPZ.Gain
