module

public import KPZ.EnvelopeMarks.Step

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

private theorem concentration (c : Constants) (hc : ∀ᶠ t : ℝ≥0 in atTop, RegularAt ξ c t) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ t : ℝ≥0 in atTop, Concentration t A c.P.p (strongCost t ξ) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hc.and (eventually_ge_atTop 1))
  obtain ⟨D,hD⟩ := eventually_atTop.mp (((capacity c (hT T le_rfl).1.lowerξ (hT T le_rfl).1.upperξ).and (eventually_ge_atTop 1)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop (T:ℝ)))
  have hd := (hD D le_rfl).1.2
  let A := (c.F+1)*D+5
  have hA : 1 ≤ A := by
    unfold A
    linarith [mul_nonneg (show 0 ≤ c.F+1 by linarith [c.hF]) (zero_le_one.trans hd)]
  refine ⟨A,hA,eventually_atTop.mpr ⟨T,?_⟩⟩
  intro t ht
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ≥0) < 2)
  induction n generalizing t with
  | zero =>
    rw [pow_zero] at hn
    exact (not_lt_of_ge (hT t ht).2 hn).elim
  | succ n ih =>
    refine (hT t ht).1.close hd le_rfl (fun L hl => (hD L hl).1.1) ?_
    intro hDt s hs hs'
    have hsT := NNReal.coe_le_coe.mp ((hD _ hDt).2.trans hs)
    have hn' : s < 2^n := by
      rw [pow_succ'] at hn
      exact lt_of_mul_lt_mul_left (hs'.trans_lt hn) (by norm_num)
    exact ⟨(hT s hsT).1,ih s hsT hn'⟩

theorem strong_tail (hξ : 1/4 < ξ) (hξ' : ξ < 1/2) :
    ∃ A p : ℝ, 1 ≤ A ∧ 1 ≤ p ∧
      ∀ᶠ t : ℝ≥0 in atTop, Concentration t A p (strongCost t ξ) := by
  obtain ⟨c,hc⟩ := regularAt hξ hξ'.le
  obtain ⟨A,hA,h⟩ := concentration c hc
  exact ⟨A,c.P.p,hA,c.P.exponent,h⟩

theorem strong_uniform (hξ : 1/4 < ξ) (hξ' : ξ < 1/2) :
    ∃ C q r δ : ℝ, 1 ≤ C ∧ 1 ≤ q ∧ 1 ≤ r ∧ 0 < δ ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ D u : ℝ, 1 ≤ D → 1 ≤ u → u ≤ (t:ℝ)^δ →
        (clocks t).real {ω | ¬ StrongPair t D (C*u^q) ξ ω} ≤ C*D^r*exp (-u) := by
  obtain ⟨A,p,hA,_,h⟩ := strong_tail hξ hξ'
  exact strong_uniform_of_tail (by linarith) hξ' hA h

end
end KPZ.EnvelopeMarks
