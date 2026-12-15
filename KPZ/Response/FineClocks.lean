module

public import KPZ.Response.UnitCoordinates
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open scoped ENNReal

private theorem summable_step : Summable step := by
  unfold step
  simpa only [inv_pow] using summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)

private theorem eventually_good {P : ℕ → Timeline → Prop} {C : ℝ}
    (h : ∀ n, process.real {ξ | ¬P n ξ} ≤ C*step n) :
    ∀ᵐ ξ ∂process, ∀ᶠ n in atTop, P n ξ := by
  have hs : ∑' n, process {ξ | ¬P n ξ} ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr
      (summable_step.mul_left C).tsum_ofReal_ne_top)
    apply tsum_le_tsum
    intro n
    have hh := ENNReal.ofReal_le_ofReal (h n)
    rw [ofReal_measureReal] at hh
    exact hh
  filter_upwards [ae_eventually_notMem hs] with ξ hξ
  exact hξ.mono fun _ h => not_not.mp h

theorem fine (m : ℤ) (B : Box) : ∀ᵐ ξ ∂process, ∀ᶠ n in atTop,
    ∀ j, (ξ (bin m n j) B).length ≤ 1 := by
  apply eventually_good (C := (B.card:ℝ)^2)
  intro n
  let E := fun j => {ξ : Timeline | ¬(ξ (bin m n j) B).length ≤ 1}
  have hh (j) : process.real (E j) ≤ (B.card*step n:ℝ)^2 := by
    have hp := ((Witness.length_law B (rate n)).comp
      (clocks_in _ B)).comp (bin_law n (m,j))
    have he := hp.measureReal_preimage (s := {k | ¬ k ≤ 1})
      MeasurableSet.of_discrete.nullMeasurableSet
    exact he.le.trans (by simpa [rate,Real.coe_toNNReal _ (step_pos n).le] using
      Witness.poisson_multiple (B.card*rate n))
  apply le_trans _ ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum (fun i _ => hh i)).trans ?_))
  · refine measureReal_mono ?_
    exact fun _ h => Set.mem_iUnion.mpr (not_forall.mp h)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  unfold step
  exact le_of_eq (by field_simp)

theorem quiet (a : ℝ) (B : Box) : ∀ᵐ ξ ∂process, ∀ᶠ n in atTop,
    ξ (a-step n,a+step n) B = [] := by
  apply eventually_good (C := (B.card:ℝ)*2)
  intro n
  let u := duration (a-step n) (a+step n)
  let t : ℝ≥0 := B.card*u
  have hp := ((Witness.length_law B u).comp
    (clocks_in _ B)).comp (clock_law (a-step n) (a+step n))
  have hh := hp.measureReal_preimage (s := ({0} : Set ℕ)ᶜ)
    MeasurableSet.of_discrete.nullMeasurableSet
  have he : (u:ℝ) = 2*step n := by
    unfold u duration
    rw [Real.coe_toNNReal _ (by linarith only [step_pos n])]
    ring
  have h : (poissonMeasure t).real ({0} : Set ℕ)ᶜ ≤ (B.card:ℝ)*2*step n := by
    rw [probReal_compl_eq_one_sub .of_discrete,poissonMeasure_real_singleton]
    have ht : (t:ℝ) = (B.card:ℝ)*2*step n := by unfold t; push_cast; rw [he]; ring
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,← ht]
    linarith only [add_one_le_exp (-(t:ℝ))]
  refine le_trans (measureReal_mono ?_) (hh.le.trans h)
  exact fun _ hn he => hn (List.length_eq_zero_iff.mp he)

theorem subinterval {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) (B : Box) :
    ∀ᵐ ξ ∂process, ξ (a,d) B = [] → ξ (b,c) B = [] := by
  filter_upwards [concat ha (hb.trans hc),concat hb hc] with ξ h₁ h₂ h
  rw [h₁,h₂,join] at h
  exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).1

end Coordinates

end Response

end
end KPZ
