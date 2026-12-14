module

public import KPZ.Passage
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter Topology
open scoped NNReal ENNReal Classical
noncomputable section

@[fun_prop] theorem weight_measurable (N n : ℕ) :
    Measurable (fun t : ℝ => weight N t.toNNReal n) := by
  unfold weight
  fun_prop

theorem weight_integral {N : ℕ} (hN : 0 < (N : ℝ)) (n : ℕ) :
    ∫⁻ t : ℝ in Set.Ioi 0, weight N t.toNNReal n =
      ENNReal.ofReal (1 / (N : ℝ)^(n+1)) := by
  let f (t : ℝ) := t^n * exp (-(N*t)) / n.factorial
  have hi : ∫ t in Set.Ioi 0, f t = 1 / (N : ℝ)^(n+1) := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < (n : ℝ)+1) hN
    rw [Gamma_nat_eq_factorial,← Nat.cast_succ,Real.rpow_natCast,one_div,inv_pow] at h
    simp only [Nat.cast_succ,add_sub_cancel_right,rpow_natCast] at h
    unfold f
    rw [integral_div,h,mul_div_cancel_right₀ _ (by positivity : (n.factorial : ℝ) ≠ 0),one_div]
  have hfi : IntegrableOn f (Set.Ioi 0) := by
    by_contra h
    have hh := integral_undef h
    exact (show 0 < 1 / (N : ℝ)^(n+1) by positivity).ne (hh.symm.trans hi)
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    change 0 ≤ f t
    unfold f
    positivity
  rw [← hi,ofReal_integral_eq_lintegral_ofReal hfi hn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [weight,coe_toNNReal _ ht.le,neg_mul,mul_comm (exp _)]

namespace Target

variable (P : Target) (B : Box)

def misses (r : History) (n : ℕ) : ℝ :=
  ∑ w ∈ words B n, if P.hit (r ++ w) then (0 : ℝ) else 1

theorem misses_nonneg (r : History) (n : ℕ) : 0 ≤ P.misses B r n :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem remaining_eq_sum (r : History) (n : ℕ) :
    P.remaining B n r =
      ∑ k ∈ Finset.range n, P.misses B r k / (B.card : ℝ)^(k+1) := by
  induction n generalizing r with
  | zero => simp [remaining]
  | succ n ih =>
    rw [remaining]
    split
    · rename_i hr
      have hp (w : History) := P.mono (List.sublist_append_left r w) hr
      simp [misses,hp]
    rename_i hr
    rw [Finset.sum_range_succ',add_div,add_comm]
    congr 1
    · simp_rw [ih]
      rw [Finset.sum_comm,Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_div,div_div]
      simp only [misses,words_sum_succ,List.append_assoc,List.cons_append,List.nil_append,
        pow_succ]
    · simp [misses,words,hr]

def survival (t : ℝ) := historyLaw B t.toNNReal {r | ¬P.hit r}

theorem survival_series (t : ℝ) :
    P.survival B t = ∑' n, weight B.card t.toNNReal n * ENNReal.ofReal (P.misses B [] n) := by
  unfold survival
  rw [← lintegral_indicator_one (show MeasurableSet {r | ¬P.hit r} from .of_discrete),
    history_integral]
  refine tsum_congr fun n => ?_
  unfold misses
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split <;> norm_num)]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : P.hit r <;> simp [Set.indicator,hr]

@[fun_prop] theorem measurable_survival : Measurable (P.survival B) := by
  simp_rw [funext (P.survival_series B)]
  apply Measurable.tsum
  intro n
  exact (weight_measurable B.card n).mul_const _

theorem Feasible.mean {P : Target} {B : Box} (h : P.Feasible B) :
    ∫⁻ t in Set.Ioi (0 : ℝ), P.survival B t = ENNReal.ofReal (P.cost B []) := by
  simp_rw [survival_series]
  rw [lintegral_tsum (f := fun n (t : ℝ) =>
    weight B.card t.toNNReal n * ENNReal.ofReal (P.misses B [] n))
      (fun n => ((weight_measurable B.card n).mul_const _).aemeasurable)]
  have hn (n : ℕ) : 0 ≤ (1 : ℝ) / (B.card : ℝ)^(n+1) := by positivity
  simp_rw [lintegral_mul_const _ (weight_measurable _ _),weight_integral h.card_pos,
    ← ENNReal.ofReal_mul (hn _),one_div,
    inv_mul_eq_div]
  refine tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _) ?_
  apply (ENNReal.tendsto_ofReal (h.limit [])).congr
  intro n
  rw [remaining_eq_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ =>
    div_nonneg (P.misses_nonneg B [] k) (by positivity))]

end Target
end
end KPZ
