module

public import KPZ.ReferenceShape.Tilt

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}

theorem log_factor (a b : Rate) :
    log (factor a b) ≤ (b.val-a.val)*slope b := by
  have ha := a.property.1
  have hb := b.property.1
  have ha' := sub_pos.mpr a.property.2
  have hb' := sub_pos.mpr b.property.2
  rw [factor,log_mul (by positivity) (by positivity)]
  apply le_trans (add_le_add (log_le_sub_one_of_pos (div_pos ha' hb'))
    (log_le_sub_one_of_pos (div_pos ha hb)))
  unfold Reference.slope
  field_simp
  linarith

def crossing (a b : Rate) (r : ℝ) (I : Finset ℤ) : Set Row :=
  {x | r ≤ (b.val-a.val)*((∑ i ∈ I, x i) - I.card*slope b)}

theorem crossing_measurable (a b : Rate) (r : ℝ) (I : Finset ℤ) :
    MeasurableSet (crossing a b r I) :=
  measurableSet_le measurable_const (by fun_prop)

theorem crossing_rate {I : Finset ℤ} {E : Set Row} (he : MeasurableSet E)
    (hs : E ⊆ crossing a b r I)
    (hd : ∀ x y : Row, EqOn x y I → (x ∈ E ↔ y ∈ E)) :
    ENNReal.ofReal (exp r) * iid (stepLaw a) E ≤ iid (stepLaw b) E := by
  let f := E.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator he
  have hl : Uses I f := by
    intro x y hxy
    by_cases hx : x ∈ E
    · simp [f,hx,(hd _ _ hxy).mp hx]
    simp [f,hx,mt (hd _ _ hxy).mpr hx]
  have hp := pow_pos (factor_pos a b) I.card
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp
  have hh (μ : Measure Row) : (∫⁻ x, f x ∂μ) = μ E := lintegral_indicator_one he
  rw [← hh,← hh,← tilt_rows a b hf hl,← mul_assoc,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ E
  · apply mul_le_mul_left
    rw [← ENNReal.ofReal_mul hp.le]
    apply ENNReal.ofReal_le_ofReal
    rw [← log_le_iff_le_exp (by positivity),log_mul hp.ne' (exp_pos _).ne',log_exp,log_pow]
    have h := hs hx
    change r ≤ (b.val-a.val)*((∑ i ∈ I, x i) - I.card*slope b) at h
    linarith only [h,mul_le_mul_of_nonneg_left (log_factor a b)
      (show 0 ≤ (I.card:ℝ) by positivity)]
  simp [f,hx]

theorem first_crossing (a b : Rate) (r : ℝ) {I : ℕ → Finset ℤ} (hI : Monotone I) :
    Except (iid (stepLaw a)) (exp (-r)) (fun x => ∀ n, x ∉ crossing a b r (I n)) := by
  let E (n : ℕ) := crossing a b r (I n)
  have hm (n) : MeasurableSet (E n) := crossing_measurable _ _ _ _
  have hd (n) (x y : Row) (h : EqOn x y (I n)) : x ∈ E n ↔ y ∈ E n := by
    simp only [E,crossing,mem_ofPred_eq,Finset.sum_congr rfl (fun i hi => h (show i ∈ I n from hi))]
  have ht (n : ℕ) : ENNReal.ofReal (exp r) * iid (stepLaw a) (disjointed E n) ≤
      iid (stepLaw b) (disjointed E n) := by
    apply crossing_rate (MeasurableSet.disjointed hm n) (disjointed_subset E n)
    intro x y h
    simp only [disjointed_eq_inter_compl,mem_inter_iff,mem_iInter,mem_compl_iff,hd n x y h]
    exact and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk =>
      not_congr (hd k x y (h.mono (hI (le_of_lt hk))))
  have hu : ENNReal.ofReal (exp r) * iid (stepLaw a) (⋃ n, E n) ≤ 1 := by
    rw [← iUnion_disjointed,measure_iUnion (disjoint_disjointed E) (MeasurableSet.disjointed hm),
      ← ENNReal.tsum_mul_left]
    apply (tsum_le_tsum ht).trans
    rw [← measure_iUnion (disjoint_disjointed E) (MeasurableSet.disjointed hm)]
    exact prob_le_one
  have hv := ENNReal.toReal_mono ENNReal.one_ne_top hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_one] at hv
  have he : {x | ¬∀ n, x ∉ crossing a b r (I n)} = ⋃ n, E n := by ext; simp [E]
  rw [Comparison.Endpoint.Except,he,exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact hv

end
end KPZ.ReferenceShape
