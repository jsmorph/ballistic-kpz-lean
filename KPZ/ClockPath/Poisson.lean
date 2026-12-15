module

public import KPZ.ClockPath.Counts

@[expose] public section

namespace KPZ.ClockPath

open Intervals MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : ℤ → ℝ≥0 → Ω → ℕ}

structure PoissonFamily (N : ℤ → ℝ≥0 → Ω → ℕ) (P : Measure Ω) : Prop where
  measurable : ∀ i t, Measurable (N i t)
  zero : ∀ᵐ ω ∂P, ∀ i, N i 0 ω = 0
  monotone : ∀ᵐ ω ∂P, ∀ i, Monotone (fun t => N i t ω)
  right : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), ∀ᶠ u in 𝓝[>] t, N i u ω = N i t ω
  independent : iIndepFun (fun i ω t => N i t ω) P
  increments : ∀ i, HasIndepIncrements (N i) P
  law : ∀ i, ∀ {s t : ℝ≥0}, s ≤ t →
    MeasurePreserving (fun ω => N i t ω - N i s ω) P (poissonMeasure (t-s))

theorem poisson_count : PoissonFamily count process := by
  refine ⟨measurable_count,Eventually.of_forall fun ξ i => count_zero i ξ,?_,?_,
    count_independent,count_increments,increment_law⟩
  · filter_upwards [regular_history] with ξ hr i s t h
    exact (hr.prefix (NNReal.coe_le_coe.mpr h) {i}).length_le
  filter_upwards [regular_history] with ξ hr i t
  have ht : Tendsto (fun s : ℝ≥0 => (s:ℝ)) (𝓝[>] t) (𝓝[>] (t:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using NNReal.coe_lt_coe.mpr hs
  filter_upwards [ht.eventually (hr.right _ {i})] with s hs using congrArg List.length hs

abbrev Sample := ℤ → ℝ≥0 → ℕ

def sample (N : ℤ → ℝ≥0 → Ω → ℕ) (ω : Ω) : Sample := fun i t => N i t ω

namespace PoissonFamily

theorem measurable_sample (h : PoissonFamily N P) : Measurable (sample N) :=
  Measurable.of_eval fun i => Measurable.of_eval fun t => h.measurable i t

private def times (J : Finset ℝ≥0) : Fin (J.card+1) → ℝ≥0 :=
  Fin.cons 0 fun j => (J.orderIsoOfFin rfl j).val

private theorem sorted (J : Finset ℝ≥0) : Monotone (times J) := by
  intro i j hij
  cases i using Fin.cases with
  | zero => rw [times,Fin.cons_zero]; exact zero_le
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge hij (Fin.succ_pos _)).elim
    | succ j =>
      simp only [times,Fin.cons_succ]
      exact (J.orderIsoOfFin rfl).monotone (Fin.succ_le_succ_iff.mp hij)

private def partialSum {n : ℕ} (d : Fin n → ℕ) : Fin (n+1) → ℕ :=
  Fin.induction (motive := fun _ => ℕ) 0 fun i a => a + d i

private theorem partialSum_eq {n : ℕ} {x : Fin (n+1) → ℕ} (hx : Monotone x) (hz : x 0 = 0) :
    partialSum (fun j => x j.succ - x j.castSucc) = x := by
  funext i
  induction i using Fin.induction with
  | zero => exact hz.symm
  | succ j ih =>
    rw [partialSum,Fin.induction_succ]
    change partialSum _ j.castSucc + (x _ - x _) = _
    rw [ih,Nat.add_sub_of_le (hx (Fin.castSucc_le_succ j))]

private def values (J : Finset ℝ≥0) (d : Fin J.card → ℕ) (t : J) : ℕ :=
  partialSum d ((J.orderIsoOfFin rfl).symm t).succ

private def differences (N : ℤ → ℝ≥0 → Ω → ℕ) (i : ℤ) (J : Finset ℝ≥0) (ω : Ω)
    (j : Fin J.card) : ℕ :=
  N i (times J j.succ) ω - N i (times J j.castSucc) ω

variable [IsProbabilityMeasure P]

private theorem finite_law (h : PoissonFamily N P) (i : ℤ) (J : Finset ℝ≥0) :
    (P.map (fun ω t => N i t ω)).map J.restrict =
      (Measure.pi fun j : Fin J.card =>
        poissonMeasure (times J j.succ - times J j.castSucc)).map (values J) := by
  have hm (j : Fin J.card) := h.law i (sorted J (Fin.castSucc_le_succ j))
  have hd : P.map (differences N i J) = Measure.pi (fun j : Fin J.card =>
      poissonMeasure (times J j.succ - times J j.castSucc)) := by
    have hi := (iIndepFun_iff_map_fun_eq_pi_map
      (fun j => (hm j).measurable.aemeasurable)).mp (h.increments i J.card (times J) (sorted J))
    simp_rw [fun j => (hm j).map_eq] at hi
    exact hi
  rw [Measure.map_map J.measurable_restrict (Measurable.of_eval (h.measurable i)),
    ← hd,Measure.map_map (show Measurable (values J) from .of_discrete)
      (show Measurable (differences N i J) from Measurable.of_eval fun j => (hm j).measurable)]
  apply Measure.map_congr
  filter_upwards [h.zero,h.monotone] with ω hz hω
  have he := partialSum_eq ((hω i).comp (sorted J))
    (show N i (times J 0) ω = 0 by rw [times,Fin.cons_zero,hz])
  funext t
  simp only [Function.comp_apply, Finset.restrict, values]
  change partialSum (differences N i J ω) = _ at he
  simp only [he,Function.comp_apply,times,Fin.cons_succ,OrderIso.apply_symm_apply]

theorem site_law (h : PoissonFamily N P) (i : ℤ) :
    P.map (fun ω t => N i t ω) = process.map (fun ξ t => count i t ξ) := by
  apply IsProjectiveLimit.unique _
    (show IsProjectiveLimit (process.map (fun ξ t => count i t ξ))
      (fun J => (process.map (fun ξ t => count i t ξ)).map J.restrict) from fun _ => rfl)
  intro J
  exact (h.finite_law i J).trans (poisson_count.finite_law i J).symm

theorem sample_law (h : PoissonFamily N P) :
    MeasurePreserving (sample N) P (process.map (sample count)) := by
  refine ⟨h.measurable_sample,?_⟩
  have hn := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i => Measurable.of_eval (h.measurable i))).mp h.independent
  have hc := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i => Measurable.of_eval (measurable_count i))).mp count_independent
  simp_rw [h.site_law] at hn
  exact hn.trans hc.symm

end PoissonFamily

end
end KPZ.ClockPath
