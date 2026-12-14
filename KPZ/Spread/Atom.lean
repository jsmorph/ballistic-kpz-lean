module

public import KPZ.Spread.Insert

@[expose] public section

namespace KPZ.Spread

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section

variable {B : Box} {t : ℝ≥0} {x : ℤ}

theorem initial_stay (r : History) (x : ℤ) : best r x < best (x::r) x := by
  obtain ⟨w,h,he⟩ := best_attained r x
  have hp : Path (x::r) x (.stay::w) := .act .stay h
  simpa [score,Move.reward,he,Nat.add_comm] using hp.le_best

def exceed (x : ℤ) (k : ℕ) (r : History) : ℝ := if k < best r x then 1 else 0

theorem exceed_bounds (x : ℤ) (k : ℕ) (r : History) : exceed x k r ∈ Set.Icc (0:ℝ) 1 := by
  unfold exceed
  split <;> simp

theorem exceed_sum (hx : x ∈ B) (k : ℕ) (r : History) :
    B.card * exceed x k r + {s | best s x = k}.indicator (1 : History → ℝ) r ≤
      ∑ i ∈ B, exceed x k (i :: r) := by
  have hs : ∑ i ∈ B, (exceed x k r + if i = x then
      {s | best s x = k}.indicator (1 : History → ℝ) r else 0) =
      B.card * exceed x k r + {s | best s x = k}.indicator (1 : History → ℝ) r := by
    simp [Finset.sum_add_distrib,hx]
  rw [← hs]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm := best_mono (List.Sublist.cons i (List.Sublist.refl r)) x
  by_cases h : i = x
  · subst i
    have hh := initial_stay r x
    simp only [ite_true,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,exceed]
    split_ifs <;> first | omega | norm_num
  rw [ite_eq_right h,add_zero]
  unfold exceed
  split_ifs <;> first | omega | norm_num

theorem exceed_lp (B : Box) (t : ℝ≥0) (x : ℤ) (k : ℕ) :
    MemLp (exceed x k) 2 (historyLaw B t) :=
  memLp_of_bounded (ae_of_all _ (exceed_bounds x k)) Measurable.of_discrete.aestronglyMeasurable 2

theorem atom_covariance (hx : x ∈ B) (t : ℝ≥0) (k : ℕ) :
    t * (historyLaw B t).real {r | best r x = k} ≤
      cov[rings, exceed x k; historyLaw B t] := by
  have hi : Integrable (fun r => ∑ i ∈ B, exceed x k (i::r)) (historyLaw B t) := by
    refine integrable_finsetSum B fun i _ => Integrable.of_bound
      Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun r => ?_)
    simp only [Real.norm_eq_abs,exceed]
    split <;> norm_num
  have he := (first_ring B t (exceed x k) (fun r => (exceed_bounds _ _ r).1) hi).2
  have hf := (exceed_lp B t x k).integrable (by norm_num)
  let S := {r | best r x = k}
  have hg : Integrable (S.indicator (1 : History → ℝ)) (historyLaw B t) :=
    (integrable_const _).indicator .of_discrete
  have hl := integral_mono ((hf.const_mul B.card).add hg) hi (exceed_sum hx k)
  simp only [Pi.add_apply] at hl
  rw [integral_add (hf.const_mul B.card) hg,integral_const_mul,
    integral_indicator_one MeasurableSet.of_discrete] at hl
  rw [covariance_eq_sub (rings_variance B t).1 (exceed_lp B t x k),(rings_mean B t).2]
  change _ ≤ (∫ r, rings r * exceed x k r ∂historyLaw B t) - _
  rw [he]
  unfold S at hl
  linarith only [mul_le_mul_of_nonneg_left hl t.coe_nonneg]

theorem atom_bound (hx : x ∈ B) (ht : 0 < t) (k : ℕ) :
    t * (historyLaw B t).real {r | best r x = k} ≤ √(t*B.card)/2 := by
  apply (atom_covariance hx t k).trans
  obtain ⟨h₂,hv⟩ := rings_variance B t
  have hf := exceed_lp B t x k
  have hu := variance_le_sq_of_bounded (ae_of_all _ (exceed_bounds x k)) hf.aemeasurable
  have hB := Finset.card_pos.mpr ⟨x,hx⟩
  have hp : 0 < (t:ℝ)*B.card := by positivity
  have hn := variance_nonneg (rings - (2*√(t*B.card)) • exceed x k) (historyLaw B t)
  rw [variance_sub h₂ (hf.const_smul _),variance_smul,covariance_smul_right,hv,
    mul_pow,sq_sqrt hp.le] at hn
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hp)
  linarith only [hn,mul_le_mul_of_nonneg_left hu hp.le,sq_sqrt hp.le]

end
end KPZ.Spread
