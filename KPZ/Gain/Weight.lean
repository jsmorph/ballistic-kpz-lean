module

public import KPZ.Gain.Counts

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

open Range Fields Calibration Barrier
open CurvatureVariance.Infra.Entropy

variable {L T : ℕ} {P : Partition s K} {u δ α : ℝ}
open MarkedRows
open scoped BigOperators
variable {C : ℝ} {i : Fin n} {k : K}

namespace Selection

variable (q : Selection s n C) (P : Partition s K)

def weight (M : ℕ) (b : Fin n × K) :=
  𝔼 m : Fin M, (grid s n).real {ω | P.tag (q.center b.1 m ω) = b.2}

def hidden (t : Finset (Fin n × K)) (i : Fin n) (m : ℕ) :=
  {ω | (i,P.tag (q.center i m ω)) ∈ t}

theorem hidden_measurable (t : Finset (Fin n × K)) (i : Fin n) (m : ℕ) :
    MeasurableSet (q.hidden P t i m) := q.center_test i m (fun z => (i,P.tag z) ∈ t)

theorem weight_nonneg (M : ℕ) (b : Fin n × K) : 0 ≤ q.weight P M b :=
  Finset.expect_nonneg (fun _ _ => measureReal_nonneg)

theorem weight_row [Fintype K] [NeZero M] (i : Fin n) :
    (∑ k, q.weight P M (i,k)) ≤ 1 := by
  unfold weight
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro m _
  let f (k : K) := {ω | P.tag (q.center i m ω) = k}
  have hd : Pairwise (Function.onFun Disjoint f) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hx hy => h (hx.symm.trans hy)
  rw [← measureReal_iUnion_fintype hd (fun k => q.center_test i m (fun z => P.tag z = k))]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem hidden_probability [Fintype K] (t : Finset (Fin n × K)) :
    (∑ i, 𝔼 m : Fin M, (grid s n).real (q.hidden P t i m)) ≤ ∑ b ∈ t, q.weight P M b := by
  classical
  have he : t = Finset.univ.filter (· ∈ t) := by ext; simp
  conv_rhs => lhs; rw [he]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter]
  unfold weight
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro m _
  apply le_trans _ (measureReal_biUnion_finset_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  exact Set.mem_iUnion₂.mpr ⟨P.tag (q.center i m ω), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hω⟩,rfl⟩

end Selection

end
end KPZ.Gain
