module

public import KPZ.Witness.UnitLaw

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

open ProbabilityTheory Real
open scoped NNReal

theorem length_law (B : Box) (t : ℝ≥0) :
    MeasurePreserving List.length (historyLaw B t) (poissonMeasure (B.card*t)) := by
  refine ⟨.of_discrete, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf .of_discrete,history_integral,poissonMeasure,lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  have hc : ∑ r ∈ words B n, f r.length = (B.card : ℝ≥0∞)^n * f n := by
    calc
      _ = ∑ _ ∈ words B n, f n :=
        Finset.sum_congr rfl fun r hr => by rw [(mem_words.mp hr).1]
      _ = _ := by simp [nsmul_eq_mul]
  rw [hc,← mul_assoc,lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
  rw [weight,← ENNReal.ofReal_natCast B.card,← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),NNReal.coe_mul,NNReal.coe_natCast,mul_pow,neg_mul]
  congr 2
  ring

theorem poisson_multiple (t : ℝ≥0) :
    (poissonMeasure t).real {k | ¬ k ≤ 1} ≤ (t : ℝ)^2 := by
  have he : {k : ℕ | ¬ k ≤ 1} = ({0} ∪ {1} : Set ℕ)ᶜ := by ext; simp; omega
  rw [he,probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    measureReal_union (by simp) MeasurableSet.of_discrete,poissonMeasure_real_singleton,
    poissonMeasure_real_singleton]
  simp only [pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,mul_one,Nat.cast_one,div_one]
  linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-(t:ℝ))) (by positivity : 0 ≤ 1+(t:ℝ))]

theorem multiple_bound (B : Box) (t : ℝ≥0) (n : ℕ) :
    (ticks (historyLaw B t) n).real {rs | ¬∀ r ∈ rs, r.length ≤ 1} ≤ n*(B.card*t : ℝ)^2 := by
  let μ := historyLaw B t
  let ν := Measure.pi fun _ : Fin n => μ
  let E (i : Fin n) := {f : Fin n → History | ¬ (f i).length ≤ 1}
  have hm (i : Fin n) : ν.real (E i) ≤ (B.card*t : ℝ)^2 := by
    have hp := (length_law B t).comp (measurePreserving_eval (fun _ : Fin n => μ) i)
    have hl := hp.measureReal_preimage (s := {k | ¬ k ≤ 1})
      MeasurableSet.of_discrete.nullMeasurableSet
    exact hl.le.trans (by simpa using poisson_multiple (B.card*t))
  rw [← (ofFn_ticks μ n).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  apply le_trans _ ((measureReal_iUnion_fintype_le E).trans (Finset.sum_le_sum (fun i _ => hm i))
    |>.trans (by simp))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro f hf
  change ¬∀ r ∈ List.ofFn f, r.length ≤ 1 at hf
  push Not at hf
  obtain ⟨r,hr,h⟩ := hf
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  exact Set.mem_iUnion.mpr ⟨i,h.not_ge⟩

theorem refine_bound (B : Box) (n d : ℕ) (hd : 0 < d) (E : Set History) :
    (historyLaw B n).real E ≤
      (ticks (historyLaw B (d : ℝ≥0)⁻¹) (n*d)).real
        {rs | (∀ r ∈ rs, r.length ≤ 1) ∧ rs.flatten ∈ E} + n * (B.card : ℝ)^2 / d := by
  have hl := flatten_ticks (d : ℝ≥0)⁻¹ (n*d) B
  rw [Nat.cast_mul,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one] at hl
  rw [← hl.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  have hm := multiple_bound B (d : ℝ≥0)⁻¹ (n*d)
  rw [NNReal.coe_inv,NNReal.coe_natCast,Nat.cast_mul,
    show (n : ℝ)*d*((B.card:ℝ)*(d:ℝ)⁻¹)^2 = n * (B.card : ℝ)^2 / d by
      have : (d:ℝ) ≠ 0 := by positivity
      field_simp] at hm
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add le_rfl hm))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro rs h
  by_cases hs : ∀ r ∈ rs, r.length ≤ 1
  · exact .inl ⟨hs,h⟩
  · exact .inr hs

end
end KPZ.Witness
