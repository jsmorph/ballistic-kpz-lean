module

public import KPZ.Gain.Failures
public import KPZ.Gain.Boundary
public import KPZ.Gain.Weight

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

namespace Coding

open Decoder

variable [Fintype K] (c : Coding P N u δ α) (q : Selection s n C)

variable {ε : ℝ}

theorem row_exceptions (hP : P.Fits L M T) (hu : 0 ≤ u) (t : Finset (Fin n × K))
    (m : Fin M) (i : Fin n) :
    (c.inputs n).real {p | u < rise (c.costFn m) (rowMask t i) p} ≤
      (grid s n).real (q.missed P i m) + (grid s n).real (q.hidden P t i m) +
        ((c.inputs n).real (c.failed q (fun p => c.frame m p.1) (fun p => c.sample p.1) m i) +
         (c.inputs n).real (c.failed q (fun p => c.frame m p.1)
           (fun p => c.sample (fresh (⋃ j, rowMask t j) p)) m i)) := by
  rw [← (c.initial n m).measureReal_preimage (q.missed_measurable P i m).nullMeasurableSet,
      ← (c.initial n m).measureReal_preimage (q.hidden_measurable P t i m).nullMeasurableSet]
  refine le_trans (mono_prob ?_) ((measureReal_union_le _ _).trans (add_le_add
    (measureReal_union_le _ _) (measureReal_union_le _ _)))
  filter_upwards [c.typical q hP (rowMask t i) m] with p ⟨hp,hb,hω,hν,hx⟩ hr
  by_contra he
  simp only [Set.mem_union,Set.mem_preimage,Selection.missed,Selection.hidden,failed,
    Set.mem_ofPred_eq,not_or,not_not] at he
  apply (show u < rise (c.costFn m) (rowMask t i) p from hr).not_ge
  refine retained (m:=m) hP hu t hp hb hω hν hx he.1.1 he.1.2 he.2.1 ?_
  rw [c.same_row (rowMask_within t)]
  exact he.2.2

theorem row_sum (hP : P.Fits L M T) (hu : 0 ≤ u) (t : Finset (Fin n × K))
    (hs : 2 ≤ spatialWidth s) (hc : ∀ x y, x / size s = y / size s → P.tag x = P.tag y)
    (hε : 0 < ε) (hr : Rare ε δ) (m : Fin M) :
    (∑ i, (c.inputs n).real {p | u < rise (c.costFn m) (rowMask t i) p}) ≤
      (∑ i, (grid s n).real (q.missed P i m)) + (∑ i, (grid s n).real (q.hidden P t i m)) +
        2*(ε*(1+3*C)*n) := by
  apply (Finset.sum_le_sum fun i _ => c.row_exceptions q hP hu t m i).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,two_mul]
  exact add_le_add le_rfl (add_le_add
    (c.failure_bound q hs hc hε hr m (c.initial n m) ((c.sample_law n).comp measurePreserving_fst))
    (c.failure_bound q hs hc hε hr m (c.initial n m) (c.collectively _)))

theorem chance_rows [NeZero M] (hP : P.Fits L M (n*L)) (hn : 1 ≤ n) (hL : 0 < L)
    (hu : 0 ≤ u) (hs : 0 < s) (hw : 2 ≤ spatialWidth s)
    (hc : ∀ x y, x / size s = y / size s → P.tag x = P.tag y)
    (hε : 0 < ε) (hr : Rare ε δ) (t : Finset (Fin n × K)) :
    (∑ i, chance (c.μ n) (c.costFn (M:=M)) (rowMask t i) u) ≤
      (48*C/L+2*ε*(1+3*C))*n + ∑ b ∈ t, q.weight P M b := by
  have hh := Finset.expect_le_expect (s := Finset.univ) fun m _ =>
    c.row_sum q hP hu t hw hc hε hr m
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    Finset.expect_sum_comm,Finset.expect_sum_comm,Finset.expect_sum_comm] at hh
  apply hh.trans
  linarith only [q.miss_probability hs hn hL hP,q.hidden_probability (M:=M) P t]

end Coding

end
end KPZ.Gain
