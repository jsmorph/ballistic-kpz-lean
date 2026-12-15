module

public import ProbabilityBasics.Foundations.BK.Theorem16
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory ProbabilityBasics.BK Set

namespace DisjointRings

variable {a b : ℕ}

private theorem cross (t : ℝ≥0) (h : a ≤ b) (n : ℕ) :
    poissonMeasure t {a} * poissonMeasure t {b+n} ≤
      poissonMeasure t {b} * poissonMeasure t {a+n} := by
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),ENNReal.toReal_mul,
    ENNReal.toReal_mul]
  simp only [← measureReal_def,poissonMeasure_real_singleton,div_mul_div_comm]
  have hd : b.factorial * (a+n).factorial ≤ a.factorial * (b+n).factorial := by
    rw [← Nat.factorial_mul_ascFactorial,← Nat.factorial_mul_ascFactorial b,mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.ascFactorial_le n (Nat.succ_le_succ h)))
  rw [show exp (-t)*(t:ℝ)^a * (exp (-t)*t^(b+n)) =
    exp (-t)*t^b * (exp (-t)*t^(a+n)) by rw [pow_add,pow_add];ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hd)

private theorem interval_sum (μ : Measure ℕ) (a : ℕ) :
    μ (Ici a) = ∑' n : ℕ, μ {a+n} := by
  have hh : Ici a = ⋃ n : ℕ, {a+n} := by
    ext x
    simp only [mem_Ici,mem_iUnion,mem_singleton_iff]
    exact ⟨Nat.exists_eq_add_of_le,by rintro ⟨n,rfl⟩; omega⟩
  rw [hh]
  exact measure_iUnion (fun i j hij => Set.disjoint_singleton.mpr
    (fun he => hij (Nat.add_left_cancel he))) (fun _ => .singleton _)

private theorem tail_ratio (t : ℝ≥0) (h : a ≤ b) :
    (poissonMeasure t).real (Ici (b+1)) * (poissonMeasure t).real (Ici a) ≤
      (poissonMeasure t).real (Ici b) * (poissonMeasure t).real (Ici (a+1)) := by
  let μ := poissonMeasure t
  have hp : μ {a} * μ (Ici b) ≤ μ {b} * μ (Ici a) := by
    rw [interval_sum μ b,interval_sum μ a,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
    exact tsum_le_tsum (cross t h)
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hp
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul] at hm
  have he (n : ℕ) : μ.real (Ici (n+1)) = μ.real (Ici n) - μ.real {n} := by
    have hh : Ici n = {n} ∪ Ici (n+1) := by ext i; simp; omega
    rw [hh,measureReal_union (Set.disjoint_singleton_left.mpr (by simp)) .of_discrete]
    ring
  change μ.real (Ici (b+1)) * μ.real (Ici a) ≤ μ.real (Ici b) * μ.real (Ici (a+1))
  rw [he b,he a]
  change μ.real {a} * μ.real (Ici b) ≤ μ.real {b} * μ.real (Ici a) at hm
  linarith only [hm]

/-- The Poisson law is new better than used in the sense of van den Berg and Kesten. -/
theorem poisson_nbu (t : ℝ≥0) : IsNBU (poissonMeasure t) := by
  intro m n
  let μ := poissonMeasure t
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),ENNReal.toReal_mul]
  change μ.real (Ici (m+n)) ≤ μ.real (Ici m) * μ.real (Ici n)
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : μ.real (Ici (m+(n+1))) ≤ μ.real (Ici n) :=
      measureReal_mono (Set.Ici_subset_Ici.mpr (by omega))
    by_cases hn : 0 < μ.real (Ici n)
    · apply le_of_mul_le_mul_right _ hn
      apply le_trans (tail_ratio t (show n ≤ m+n by omega))
      exact (mul_le_mul_of_nonneg_right ih measureReal_nonneg).trans_eq (by ring)
    exact hm.trans ((not_lt.mp hn).trans (mul_nonneg measureReal_nonneg measureReal_nonneg))

end DisjointRings

end Response

end
end KPZ
