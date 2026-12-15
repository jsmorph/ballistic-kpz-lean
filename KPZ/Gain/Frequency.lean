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

namespace Coding

open Decoder

variable [Fintype K] (c : Coding P N u δ α) (q : Selection s n C)

theorem typical (hP : P.Fits L M T) (S : Set (Coord n K)) (m : ℕ) :
    ∀ᵐ p ∂c.inputs n,
      c.Reads p.1 ∧ c.Reads (fresh S p) ∧
      RegularSample (c.frame m p.1) ∧ RegularSample (c.frame m (fresh S p)) ∧
      Chosen s (c.frame m p.1) (q.x (c.frame m p.1)) (fun i => q.R i (c.frame m p.1)) := by
  have hp : MeasurePreserving Prod.fst (c.inputs n) (Measure.infinitePi (c.μ n)) :=
    measurePreserving_fst
  have hi := (c.initial n m).quasiMeasurePreserving
  exact (hp.quasiMeasurePreserving.ae (reads hP c n)).and
    (((measurePreserving_splice (c.μ n) S).quasiMeasurePreserving.ae (reads hP c n)).and
      ((hi.ae (regular_sample s n)).and
        (((c.renew S m).quasiMeasurePreserving.ae (regular_sample s n)).and (hi.ae q.chosen))))

theorem chance_bound (hP : P.Fits L M T) (i : Fin n) (k : K) :
    Gain.hit (c.μ n) (c.costFn (M:=M)) (i,k) ≤
      𝔼 m : Fin M, (grid s n).real (q.touched P i m k) := by
  apply Finset.expect_le_expect
  intro m _
  rw [← (c.initial n m).measureReal_preimage (q.touched_measurable P i m k).nullMeasurableSet]
  apply mono_prob
  filter_upwards [c.typical q hP {Sum.inl (i,k)} m] with p h
  obtain ⟨hp,hb,hω,hν,hx⟩ := h
  exact fun hr => must_hit (m:=m) hP hp hb hω hν hx hr

include q

theorem chance_sum [NeZero M] (hP : P.Fits L M T) :
    ∑ b, Gain.hit (c.μ n) (c.costFn (M:=M)) b ≤ 24*C*n := by
  rw [Fintype.sum_prod_type, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q.total (by norm_num : (0:ℝ) ≤ 24))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (Finset.sum_le_sum fun k _ => c.chance_bound q hP i k).trans ?_
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro m _
  rw [← integral_const_mul]
  exact count_bound _ (q.touched_measurable P i m) ((q.ir i).const_mul _)
    (ae_of_all _ fun ω => hP.hits _ _ (q.one i ω))

theorem chance_one [NeZero M] (hP : P.Fits L M T) (f : Fin n → K) :
    (∑ i, Gain.hit (c.μ n) (c.costFn (M:=M)) (i,f i)) ≤ 24*(L+C)/M*n := by
  have hh (i : Fin n) :
      ∑ m : Fin M, (grid s n).real (q.touched P i m (f i)) ≤
        24*((L:ℝ)+∫ ω, q.R i ω ∂grid s n) := by
    have hu := count_bound (μ:=grid s n) (fun m : Fin M => q.touched P i m (f i))
      (fun _ => q.touched_measurable _ _ _ _) (((integrable_const (L:ℝ)).add (q.ir i)).const_mul 24)
      (ae_of_all _ fun ω => hP.shifts (f i) (q.x ω i) (q.R i ω) (q.one i ω))
    simpa only [Pi.add_apply, integral_const_mul, integral_add (integrable_const _) (q.ir i),
      integral_const,probReal_univ,one_smul] using hu
  refine (Finset.sum_le_sum fun i _ => c.chance_bound q hP i (f i)).trans ?_
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (Finset.sum_le_sum fun i _ => hh i).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  linarith only [q.total]

end Coding

end
end KPZ.Gain
