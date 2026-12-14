module

public import KPZ.Realize.Clip

@[expose] public section

namespace KPZ.Realize

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {A ε : ℝ}

theorem square_mem (hm : Measurable X) (hb : ∀ ω, |X ω| ≤ A) : MemLp X 2 μ :=
  MemLp.of_bound hm.aestronglyMeasurable A (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    exact hb ω)

theorem variance_bound (hm : Measurable X) (hb : ∀ ω, |X ω| ≤ A) : Var[X; μ] ≤ A^2 := by
  have h : ∀ ω, X ω^2 ≤ A^2 := fun ω => sq_le_sq.mpr ((hb ω).trans (le_abs_self _))
  exact (variance_le_expectation_sq hm.aestronglyMeasurable).trans
    ((integral_mono (square_mem hm hb).integrable_sq (integrable_const _) h).trans_eq (by simp))

theorem chebyshev (hm : MemLp X 2 μ) (he : 0 < ε) :
    μ.real {ω | ε ≤ |X ω-∫ η, X η ∂μ|} ≤ Var[X; μ]/ε^2 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hm he)
  rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h

variable {c : Setup} {P t r s d : ℕ} (a : Strategy c P t r) (b : Strategy c P s d)

theorem indep_j : IndepFun (fun ω => (a.j ω:ℝ))
    (fun ω => ((adapt c t a.j b.j ω:ℤ):ℝ)) (inputs c.Λ) := by
  have h := adapt_indep a.prior (b.uj.mono Set.inter_subset_left) a.mj b.mj measurable_id
  have hm : Measurable (fun j : ℤ => (j:ℝ)) := measurable_of_countable _
  exact h.comp hm hm

theorem indep_q : IndepFun a.q (adapt c t a.j b.q) (inputs c.Λ) := by
  have h := adapt_indep ((a.uj.pair a.uq).mono Set.inter_subset_right)
    (b.uq.mono Set.inter_subset_left) (a.mj.prodMk a.mq) b.mq measurable_fst
  exact h.comp measurable_snd measurable_id

theorem mem_j : MemLp (fun ω => (a.j ω:ℝ)) 2 (inputs c.Λ) := square_mem a.mj_real a.bounded_j

theorem variance_j (m : ℕ) :
    Var[fun ω => ((a.runs m).j ω:ℝ); inputs c.Λ] ≤ m*(r:ℝ)^2 := by
  induction m with
  | zero =>
    change Var[(fun _ : Inputs => ((0:ℤ):ℝ)); inputs c.Λ] ≤ _
    simp only [Int.cast_zero,Nat.cast_zero,zero_mul]
    exact (variance_zero _).le
  | succ m ih =>
    simp only [Strategy.runs_successor,Int.cast_add]
    have hd := (a.runs m).next_real a
    rw [(indep_j (a.runs m) a).variance_fun_add (mem_j _)
      (hd.memLp_iff.mpr (mem_j _)),hd.variance_eq,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ih (variance_bound a.mj_real a.bounded_j)

theorem variance_q (hb : ∀ ω, |a.q ω| ≤ A) (m : ℕ) :
    MemLp (a.runs m).q 2 (inputs c.Λ) ∧
      Var[(a.runs m).q; inputs c.Λ] ≤ m*A^2 := by
  induction m with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact ⟨memLp_const 0,(variance_zero _).le⟩
  | succ m ih =>
    have hd := (a.runs m).next_q a
    have hm := hd.memLp_iff.mpr (square_mem a.mq hb)
    refine ⟨ih.1.add hm,?_⟩
    change Var[(a.runs m).q+adapt c (t*m) (a.runs m).j a.q; inputs c.Λ] ≤ _
    rw [(indep_q (a.runs m) a).variance_add ih.1 hm,hd.variance_eq,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ih.2 (variance_bound a.mq hb)

def deviation (m : ℕ) (ω : Inputs) := ((a.runs m).j ω:ℝ)-m*a.meanJ

theorem deviation_tail (m : ℕ) (he : 0 < ε) :
    (inputs c.Λ).real {ω | ε ≤ |deviation a m ω|} ≤ m*(r:ℝ)^2/ε^2 := by
  unfold deviation
  rw [← a.runs_meanJ]
  exact (chebyshev (mem_j _) he).trans (div_le_div_of_nonneg_right
    (variance_j _ _) (sq_nonneg _))

theorem price_tail (hb : ∀ ω, |a.q ω| ≤ A) (m : ℕ) (he : 0 < ε) :
    (inputs c.Λ).real {ω | ε ≤ |(a.runs m).q ω - m*a.meanQ|} ≤ m*A^2/ε^2 := by
  obtain ⟨hm,hu⟩ := variance_q a hb m
  rw [← a.runs_meanQ]
  exact (chebyshev hm he).trans (div_le_div_of_nonneg_right hu (sq_nonneg _))

theorem fee_tail (m : ℕ) (he : 0 < ε) :
    (inputs c.Λ).real {ω | ε ≤ (a.runs m).e ω} ≤ m*a.meanE/ε := by
  rw [← a.runs_meanE,le_div_iff₀' he]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (a.runs m).nonneg) (a.runs m).ie _

end
end KPZ.Realize
