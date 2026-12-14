module

public import KPZ.Passage
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter
open scoped NNReal ENNReal Classical
noncomputable section

variable {B : Box} {F : History → ℝ} {v : ℝ}

theorem words_sum_growth (hv : 0 ≤ v) (hs : ∀ r, ∑ i ∈ B, F (r ++ [i]) ≤ v * F r)
    (n : ℕ) (u : History) : ∑ r ∈ words B n, F (u ++ r) ≤ v^n * F u := by
  induction n generalizing u with
  | zero => simp [words]
  | succ n ih =>
    rw [words_sum_succ,pow_succ,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hs u) (pow_nonneg hv _))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by simpa using ih (u ++ [i])

theorem history_growth (hF : ∀ r, 0 ≤ F r) (hv : 0 ≤ v)
    (hs : ∀ r, ∑ i ∈ B, F (r ++ [i]) ≤ v * F r) (t : ℝ≥0) :
    ∫⁻ r, ENNReal.ofReal (F r) ∂historyLaw B t ≤ ENNReal.ofReal (exp ((v - B.card)*t) * F []) := by
  rw [history_integral, ENNReal.ofReal_mul (exp_pos _).le,← weight_moment B.card t hv,
    ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun n => ?_
  rw [mul_assoc,← ENNReal.ofReal_mul (pow_nonneg hv _),
    ← ENNReal.ofReal_sum_of_nonneg (fun r _ => hF r)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by simpa using words_sum_growth hv hs n [])) _

theorem exp_chord {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) (z : ℝ) :
    exp (z*d) ≤ 1 + (exp z - 1) * d := by
  have h := convexOn_exp.2 (Set.mem_univ z) (Set.mem_univ 0) hd (sub_nonneg.mpr hu)
    (add_sub_cancel _ _)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at h
  rw [mul_comm z]
  linarith

namespace Target

def potential (P : Target) (B : Box) (z : ℝ) (r : History) :=
  if P.hit r ∧ z < 0 then 0 else exp (-z * P.cost B r)

variable {P : Target}

theorem potential_nonneg (P : Target) (B : Box) (z : ℝ) (r : History) :
    0 ≤ P.potential B z r := by
  unfold potential
  split <;> positivity

theorem potential_le (P : Target) (B : Box) (z : ℝ) (r : History) :
    P.potential B z r ≤ exp (-z * P.cost B r) := by
  unfold potential
  split
  · exact (exp_pos _).le
  · exact le_rfl

theorem Feasible.potential_step (h : P.Feasible B) (z : ℝ) (r : History) :
    ∑ i ∈ B, P.potential B z (r ++ [i]) ≤ (B.card + (exp z - 1)) * P.potential B z r := by
  by_cases hr : P.hit r
  · have hh (i : ℤ) := P.mono (List.sublist_append_left r [i]) hr
    by_cases hz : z < 0
    · simp [potential,hr,hh,hz]
    · simp [potential,hr,hh,hz,P.cost_hit B hr,P.cost_hit B (hh _),one_le_exp (le_of_not_gt hz)]
  have he : P.potential B z r = exp (-z * P.cost B r) := by simp [potential,hr]
  calc
    _ ≤ ∑ i ∈ B, (1 + (exp z - 1) * P.drop B r i) * P.potential B z r := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [he]
      apply (P.potential_le _ _ _).trans
      rw [show -z * P.cost B (r ++ [i]) = z * P.drop B r i + -z * P.cost B r by
        unfold drop; ring,exp_add]
      exact mul_le_mul_of_nonneg_right (exp_chord (h.drop_nonneg _ _) (h.drop_le r hi) z)
        (exp_pos _).le
    _ = _ := by
      rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,h.sum_drop hr]
      simp

theorem Feasible.probability (h : P.Feasible B) (t : ℝ≥0) (z : ℝ)
    (S : Set History) (hs : ∀ r ∈ S, 1 ≤ P.potential B z r) :
    historyLaw B t S ≤ ENNReal.ofReal (exp ((exp z - 1)*t - z * P.cost B [])) := by
  have hc : (1 : ℝ) ≤ B.card := by exact_mod_cast Finset.card_pos.mpr h.1
  have hv : 0 ≤ B.card + (exp z - 1) := by linarith [exp_pos z]
  have hi := history_growth (P.potential_nonneg B z) hv (h.potential_step z) t
  rw [add_sub_cancel_left] at hi
  calc
    _ ≤ ∫⁻ r, ENNReal.ofReal (P.potential B z r) ∂historyLaw B t := by
      rw [← setLIntegral_one,← lintegral_indicator (show MeasurableSet S from .of_discrete)]
      apply lintegral_mono
      intro r
      by_cases hr : r ∈ S
      · rw [Set.indicator_of_mem hr]
        exact ENNReal.one_le_ofReal.mpr (hs _ hr)
      · rw [Set.indicator_of_notMem hr]
        exact zero_le
    _ ≤ _ := by
      rw [sub_eq_add_neg,← neg_mul,exp_add]
      exact hi.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (P.potential_le _ _ _) (exp_pos _).le))

theorem Feasible.early (h : P.Feasible B) (t : ℝ≥0) {z : ℝ} (hz : 0 ≤ z) :
    historyLaw B t {r | P.hit r} ≤
      ENNReal.ofReal (exp ((exp z - 1)*t - z * P.cost B [])) := by
  refine h.probability t z _ fun r hr => ?_
  simp [potential,not_lt.mpr hz,P.cost_hit B hr]

theorem Feasible.late (h : P.Feasible B) (t : ℝ≥0) {z : ℝ} (hz : z ≤ 0) :
    historyLaw B t {r | ¬P.hit r} ≤
      ENNReal.ofReal (exp ((exp z - 1)*t - z * P.cost B [])) := by
  refine h.probability t z _ fun r hr => ?_
  change ¬P.hit r at hr
  rw [potential,ite_eq_right (by simp [hr])]
  exact one_le_exp (mul_nonneg (neg_nonneg.mpr hz) (h.nonneg _))

theorem exp_quadratic {z : ℝ} (h : |z| ≤ 1) : exp z - 1 ≤ z + z^2 := by
  have he := (le_abs_self _).trans (exp_bound h (show 0 < 2 by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial,sq_abs] at he
  nlinarith [sq_nonneg z]

theorem early_exponent {t m u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (he : t + u ≤ m) :
    ∃ z : ℝ, 0 ≤ z ∧ (exp z - 1)*t - z*m ≤ -(u^2) / (4*(m+u)) := by
  have hm : 0 ≤ m := by linarith
  let z := u / (2*(m+u))
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : |z| ≤ 1 := by
    rw [abs_of_nonneg hz]
    exact (div_le_iff₀ (by positivity : 0 < 2*(m+u))).mpr (by linarith)
  refine ⟨z,hz,?_⟩
  calc
    _ ≤ (z + z^2)*t - z*m := sub_le_sub (mul_le_mul_of_nonneg_right (exp_quadratic hz') ht) le_rfl
    _ ≤ -z*u + z^2*(m+u) := by
      nlinarith [mul_le_mul_of_nonneg_left he hz,
        mul_le_mul_of_nonneg_left (by linarith : t ≤ m+u) (sq_nonneg z)]
    _ = _ := by unfold z; field_simp; ring

theorem late_exponent {t m u : ℝ} (hm : 0 ≤ m) (hu : 0 < u) (he : m + u ≤ t) :
    ∃ z : ℝ, z ≤ 0 ∧ (exp z - 1)*t - z*m ≤ -(u^2) / (4*(m+u)) := by
  let z := -(u / (2*(m+u)))
  have hz : z ≤ 0 := neg_nonpos.mpr (by positivity)
  have hz' : |z| ≤ 1 := by
    rw [abs_of_nonpos hz]
    unfold z
    rw [neg_neg]
    exact (div_le_iff₀ (by positivity : 0 < 2*(m+u))).mpr (by linarith)
  refine ⟨z,hz,?_⟩
  calc
    _ ≤ (exp z - 1)*(m+u) - z*m := sub_le_sub
      (mul_le_mul_of_nonpos_left he (sub_nonpos.mpr (exp_le_one_iff.mpr hz))) le_rfl
    _ ≤ (z + z^2)*(m+u) - z*m := sub_le_sub
      (mul_le_mul_of_nonneg_right (exp_quadratic hz') (by positivity)) le_rfl
    _ = _ := by unfold z; field_simp; ring

theorem Feasible.early_tail (h : P.Feasible B) (t : ℝ≥0) {m u : ℝ} (hu : 0 < u)
    (ht : t + u ≤ m) (hm : m ≤ P.cost B []) :
    historyLaw B t {r | P.hit r} ≤ ENNReal.ofReal (exp (-(u^2) / (4*(m+u)))) := by
  obtain ⟨z,hz,he⟩ := early_exponent t.coe_nonneg hu ht
  exact (h.early t hz).trans (ENNReal.ofReal_le_ofReal (exp_monotone
    ((sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hm hz)).trans he)))

theorem Feasible.late_tail (h : P.Feasible B) (t : ℝ≥0) {m u : ℝ} (hu : 0 < u)
    (ht : m + u ≤ t) (hm : P.cost B [] ≤ m) :
    historyLaw B t {r | ¬P.hit r} ≤ ENNReal.ofReal (exp (-(u^2) / (4*(m+u)))) := by
  obtain ⟨z,hz,he⟩ := late_exponent ((h.nonneg _).trans hm) hu ht
  exact (h.late t hz).trans (ENNReal.ofReal_le_ofReal (exp_monotone
    ((sub_le_sub le_rfl (mul_le_mul_of_nonpos_left hm hz)).trans he)))

end Target
end
end KPZ
