module

public import KPZ.PressureBlocks.Layers

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real
open scoped Witness

variable {θ a z b M L c R : ℝ} {S U : Set ℤ} {D : Box} {n m k : ℕ}

theorem geometric_layers (hL : 0 < L) :
    (∑' j : ℕ, factor (j+1) * ENNReal.ofReal (L*exp (-2*(j+1)))) ≤ ENNReal.ofReal L := by
  let r := exp (-1)
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hs : Summable (fun j : ℕ => r^j) := summable_geometric_of_lt_one hr.le hr'
  apply le_trans (b := ∑' j : ℕ, ENNReal.ofReal (L*r) * ENNReal.ofReal (r^j))
  · apply tsum_le_tsum
    intro j
    dsimp only
    rw [factor,← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
    unfold r
    rw [← exp_nat_mul,mul_left_comm,mul_assoc,← exp_add,← exp_add]
    rw [show (j:ℝ)+1+ -2*(j+1) = -1+j*(-1) by ring]
  rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs,
    ← ENNReal.ofReal_mul (by positivity),tsum_geometric_of_lt_one hr.le hr']
  apply ENNReal.ofReal_le_ofReal
  have hu : r ≤ 1/2 := by
    rw [show r = exp (-1) from rfl,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  rw [← div_eq_mul_inv,div_le_iff₀ (by linarith)]
  nlinarith

theorem free_bound_of_savings (hθ : 0 < θ) (ha : 0 < a) (hL : 0 < L)
    (h : ∀ u : ℝ, 1/(4*θ) ≤ u →
      (law D n).real (crossing S U (-(u*a))) ≤ L*exp (-(8*θ)*u)) :
    meanFree D n (θ/a) S U ≤ factor (exp (1/2)+L) := by
  have hi : (∫⁻ r, layers θ a S U r ∂law D n) ≤ ENNReal.ofReal L := by
    unfold layers
    rw [lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable)]
    apply le_trans _ (geometric_layers hL)
    apply tsum_le_tsum
    intro j
    dsimp only
    rw [lintegral_indicator_const MeasurableSet.of_discrete]
    apply mul_le_mul_right
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    have hj : 1/(4*θ) ≤ priceLayer θ j :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
    apply (h _ hj).trans
    rw [show -(8*θ)*priceLayer θ j = -2*((j:ℝ)+1) by unfold priceLayer; field_simp; ring]
  apply le_trans (b := ∫⁻ r, factor (1/2)+layers θ a S U r ∂law D n)
  · apply lintegral_mono
    intro r
    apply free_le
    intro m k hh
    rcases lt_or_ge (1/2) (θ/a*(k-speed*m)) with he|he
    · exact (gain_layers hh hθ ha he).trans le_add_self
    exact (factor_mono he).trans le_self_add
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  apply (add_le_add le_rfl hi).trans
  rw [factor,← ENNReal.ofReal_add (exp_pos _).le hL.le]
  exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (exp (1/2)+L)])

theorem truncate_gain {r : Rows} {E : Set Rows} (h : Visit r S U m k)
    (hz : 0 < z) (hc : -(z*c) ≤ b-2) (he : speed*m-k < c → r ∈ E) :
    gain z m k ≤ factor (b-2) + E.indicator (fun _ => factor R) r +
      factor (-R) * free (2*z) S U r := by
  by_cases hl : R ≤ z*(k-speed*m)
  · apply le_add_left
    apply le_trans _ (mul_le_mul_right (h.weight _) _)
    rw [gain,gain,← factor_add]
    exact factor_mono (by linarith)
  apply le_add_right
  by_cases hh : speed*m-k < c
  · rw [Set.indicator_of_mem (he hh)]
    exact (factor_mono (le_of_not_ge hl)).trans le_add_self
  apply le_add_right
  apply factor_mono
  linarith only [hc,mul_le_mul_of_nonneg_left (le_of_not_gt hh) hz.le]


def testMass (b M : ℝ) := exp b / (3*exp (M-b+2))

theorem testMass_pos (b M : ℝ) : 0 < testMass b M := by unfold testMass; positivity

theorem truncate_integral {E : Set Rows} {T : Rows → ℝ≥0∞}
    (h : factor b < ∫⁻ r, T r ∂law D n) (hm : meanFree D n (2*z) S U ≤ factor M)
    (ht : ∀ r, T r ≤ factor (b-2) + E.indicator (fun _ => factor (M-b+2)) r +
      factor (-(M-b+2)) * free (2*z) S U r) :
    testMass b M ≤ (law D n).real E := by
  have he := h.trans_le (lintegral_mono ht)
  rw [lintegral_add_left Measurable.of_discrete,lintegral_add_left Measurable.of_discrete,
    lintegral_const,measure_univ,mul_one,lintegral_indicator_const MeasurableSet.of_discrete,
    lintegral_const_mul _ Measurable.of_discrete] at he
  have hp := he.trans_le (add_le_add le_rfl (mul_le_mul_right hm _))
  rw [← factor_add,show -(M-b+2)+M = b-2 by ring,← ofReal_measureReal (s := E)] at hp
  unfold factor at hp
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_add (exp_pos _).le (by positivity),
    ← ENNReal.ofReal_add (by positivity) (exp_pos _).le,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hp
  have hb : exp (b-2) ≤ exp b/3 := by
    rw [exp_sub]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) (by linarith [add_one_le_exp 2])
  rw [testMass,div_le_iff₀' (by positivity)]
  linarith

theorem large_free (hz : 0 < z) (hc : -(z*c) ≤ b-2)
    (h : factor b < meanFree D n z S U) (hm : meanFree D n (2*z) S U ≤ factor M) :
    testMass b M ≤ (law D n).real (crossing S U c) := by
  apply truncate_integral h hm
  intro r
  apply free_le
  exact fun m k hh => truncate_gain hh hz hc (fun he => ⟨m,k,hh,he⟩)

theorem large_fixed (hz : 0 < z) (hc : -(z*c) ≤ b-2)
    (h : factor b < meanFixed D n z S U) (hm : meanFree D n (2*z) S U ≤ factor M) :
    testMass b M ≤ (clocks n).real (offers n S U c) := by
  apply le_trans _ (direct_offer n D S U c)
  apply truncate_integral h hm
  intro r
  apply fixed_le
  exact fun x hx y hy k hh =>
    truncate_gain ⟨r,⟨[],[],by simp⟩,rfl,x,hx,y,hy,hh⟩ hz hc
      (fun he => ⟨x,hx,y,hy,k,hh,he⟩)

end
end KPZ.PressureBlocks
