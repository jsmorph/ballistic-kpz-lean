module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : ℤ → Ω → ℝ} {M : ℝ}

theorem row_variance (hm : ∀ i, MemLp (F i) 2 μ)
    (hv : ∀ i, Var[F i; μ] ≤ M^2) (hi : ∀ i j, 1000 < |i-j| → IndepFun (F i) (F j) μ)
    (S : Finset ℤ) :
    Var[fun ω => ∑ i ∈ S, F i ω; μ] ≤ S.card*(2001*M^2) := by
  rw [variance_fun_sum' (fun i _ => hm i),← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  let T := S.filter fun j => |i-j| ≤ 1000
  have hT : T.card ≤ 2001 := by
    have hs : T ⊆ Finset.Icc (i-1000) (i+1000) := by
      intro j hj
      rw [Finset.mem_Icc]
      have := abs_le.mp (Finset.mem_filter.mp hj).2
      omega
    exact (Finset.card_le_card hs).trans (by rw [Int.card_Icc]; omega)
  have he : ∑ j ∈ S, cov[F i,F j; μ] = ∑ j ∈ T, cov[F i,F j; μ] := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj h
    exact (hi _ _ (lt_of_not_ge fun h' => h (Finset.mem_filter.mpr ⟨hj,h'⟩))).covariance_eq_zero
      (hm _) (hm _)
  rw [he]
  apply (Finset.sum_le_sum (g := fun _ => M^2) ?_).trans
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (sq_nonneg _)
  intro j _
  have h := variance_nonneg (F i - F j) μ
  rw [variance_sub (hm i) (hm j)] at h
  linarith only [h,hv i,hv j]

end
end KPZ.Sharp
