module

public import KPZ.Mean
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace KPZ.Spread

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section

def rings (r : History) : ℝ := r.length

theorem weight_step (N n : ℕ) (t : ℝ≥0) :
    weight N t (n+1) * (↑(n+1:ℕ):ℝ≥0∞) = ENNReal.ofReal t * weight N t n := by
  rw [weight,weight,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),Nat.factorial_succ,pow_succ]
  push_cast
  congr 1
  field_simp

theorem first_ring_lintegral (B : Box) (t : ℝ≥0) (f : History → ℝ≥0∞) :
    ∫⁻ r, r.length * f r ∂historyLaw B t =
      ENNReal.ofReal t * ∫⁻ r, ∑ i ∈ B, f (i::r) ∂historyLaw B t := by
  rw [history_integral,history_integral,tsum_eq_zero_add' CompleteLattice.summable,
    ← ENNReal.tsum_mul_left]
  simp only [show words B 0 = {[]} from rfl,List.length_nil,Finset.sum_singleton,Nat.cast_zero,zero_mul,mul_zero,zero_add]
  refine tsum_congr fun n => ?_
  have he : (∑ r ∈ words B (n+1), (r.length:ℝ≥0∞) * f r) =
      (↑(n+1:ℕ):ℝ≥0∞) * ∑ r ∈ words B (n+1), f r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr => by rw [(mem_words.mp hr).1]
  rw [he,← mul_assoc,weight_step,words_sum_succ,Finset.sum_comm,mul_assoc]

theorem first_ring (B : Box) (t : ℝ≥0) (f : History → ℝ) (hf : ∀ r, 0 ≤ f r)
    (hi : Integrable (fun r => ∑ i ∈ B, f (i::r)) (historyLaw B t)) :
    Integrable (fun r => rings r * f r) (historyLaw B t) ∧
    (∫ r, rings r * f r ∂historyLaw B t) =
      t * ∫ r, ∑ i ∈ B, f (i::r) ∂historyLaw B t := by
  have h₁ : 0 ≤ᵐ[historyLaw B t] fun r => rings r * f r :=
    ae_of_all _ fun r => mul_nonneg (Nat.cast_nonneg _) (hf _)
  have h₂ : 0 ≤ᵐ[historyLaw B t] fun r => ∑ i ∈ B, f (i::r) :=
    ae_of_all _ fun r => Finset.sum_nonneg fun _ _ => hf _
  have he : (∫⁻ r, ENNReal.ofReal (rings r * f r) ∂historyLaw B t) =
      ENNReal.ofReal (t * ∫ r, ∑ i ∈ B, f (i::r) ∂historyLaw B t) := by
    simp_rw [rings,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    rw [first_ring_lintegral,ENNReal.ofReal_mul t.coe_nonneg,
      ofReal_integral_eq_lintegral_ofReal hi h₂]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hf _)]
  have hm : Measurable (fun r => rings r * f r) := .of_discrete
  refine ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h₁).mpr ?_⟩,?_⟩
  · rw [he]; exact ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae h₁ hm.aestronglyMeasurable,he,
    ENNReal.toReal_ofReal (mul_nonneg t.coe_nonneg (integral_nonneg_of_ae h₂))]

theorem rings_mean (B : Box) (t : ℝ≥0) :
    Integrable rings (historyLaw B t) ∧ (∫ r, rings r ∂historyLaw B t) = t*B.card := by
  simpa using first_ring B t (fun _ => 1) (fun _ => zero_le_one)
    (integrable_const _)

theorem rings_variance (B : Box) (t : ℝ≥0) :
    MemLp rings 2 (historyLaw B t) ∧ Var[rings; historyLaw B t] = t*B.card := by
  obtain ⟨hi,he⟩ := rings_mean B t
  have hsum : (fun r => ∑ i ∈ B, rings (i::r)) = fun r => ↑B.card * (rings r+1) := by
    ext r
    simp [rings,mul_add]
  obtain ⟨h₂,hv⟩ := first_ring B t rings (fun _ => Nat.cast_nonneg _)
    (by rw [hsum]; exact (hi.add (integrable_const 1)).const_mul _)
  have hl : MemLp rings 2 (historyLaw B t) :=
    (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr (by simpa [sq] using h₂)
  refine ⟨hl,?_⟩
  rw [hsum,integral_const_mul,integral_add hi (integrable_const 1),integral_const,
    probReal_univ,one_smul,he] at hv
  rw [variance_eq_sub hl,he]
  simp only [Pi.pow_apply,sq]
  rw [hv]
  ring

end
end KPZ.Spread
