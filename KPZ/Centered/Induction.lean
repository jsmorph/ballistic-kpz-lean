module

public import KPZ.Centered.Step

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

private theorem concentration (c : Constants) (hc : ∀ᶠ t : ℝ≥0 in atTop, Available c t) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ t : ℝ≥0 in atTop, Concentration t A c.P.p (strongCost t c.P.ξ) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hc.and (eventually_ge_atTop 1))
  obtain ⟨D,hD⟩ := eventually_atTop.mp (((room c).and (eventually_ge_atTop 1)).and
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
    exact ⟨(hT s hsT).1,c.P.weak hA (ih s hsT hn')⟩

theorem fixed_concentration :
    ∃ c : Constants, ∃ A : ℝ, 1 ≤ A ∧
      ∀ᶠ t : ℝ≥0 in atTop, Concentration t A c.P.p (strongCost t c.P.ξ) := by
  obtain ⟨c,hc⟩ := available
  exact ⟨c,concentration c hc⟩

theorem strong_tail :
    ∃ ξ A p : ℝ, 0 < ξ ∧ ξ < 1/2 ∧ 1 ≤ A ∧ 1 ≤ p ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → ∀ x : ℤ, |(x:ℝ)| ≤ t/2 →
        (clocks t).real {ω | A*u^p*(beta t*(1+B t x/beta t)^ξ) < |Q0 t 0 x ω-B t x|} ≤
          10*exp (-u) := by
  obtain ⟨c,A,hA,h⟩ := fixed_concentration
  exact ⟨c.P.ξ,A,c.P.p,c.P.exponent_pos,c.P.exponent_lt,hA,c.P.exponent,h⟩

theorem tail : Fields.CenteredTail := by
  obtain ⟨c,A,hA,h⟩ := fixed_concentration
  let C := max 10 A
  have hc : 10 ≤ C := le_max_left _ _
  have ha : A ≤ C := le_max_right _ _
  refine ⟨C,c.P.p,1,by linarith,zero_lt_one.trans_le c.P.exponent,zero_lt_one,?_⟩
  filter_upwards [h] with t h u hu _ x hx
  refine le_trans ?_ (((c.P.weak hA h) u hu x hx).trans
    (mul_le_mul_of_nonneg_right hc (exp_pos _).le))
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha
    (rpow_nonneg (zero_le_one.trans hu) c.P.p)) (unit_pos t x).le
  exact measureReal_mono (fun ω hω => hr.trans_lt hω) (measure_ne_top _ _)

end
end KPZ.Centered
