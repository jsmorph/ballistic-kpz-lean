module

public import KPZ.Delay.Uniform.Finite

@[expose] public section

namespace KPZ.Delay.Uniform

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Response Equilibrium
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {ω : Slice} {t n s T : ℝ≥0} {m M U L H : ℕ}
  {x y d : ℤ} {p q : History} {A B C D ε u r δ η : ℝ}

theorem flat_four (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℝ≥0 in atTop, ∀ m : ℕ, (m:ℝ) ≤ spatialWidth n →
      NormBound (clocks (n^B)) (flatIncrement m) 4 (C*beta n*(n:ℝ)) := by
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ :=
    free_drop_bound angular_contraction Centered.tail beta_growth superlinear_loss
  obtain ⟨D,hD,hl⟩ := flatLevel_norm
  let b := min δ (1/p)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b*p ≤ 1 := (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨C+2*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h,rare_motion hb B (B*8) (2*C)]
    with n hn h hr m hm
  have ht : n ≤ n^B := by simpa using NNReal.rpow_le_rpow_of_exponent_le hn hB
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have ht₀ := NNReal.coe_pos.mpr ((zero_lt_one.trans_le hn).trans_le ht)
  let u := (n:ℝ)^b
  have hu : 1 ≤ u := one_le_rpow hn' hb.le
  have hup : u^p ≤ n := by
    unfold u
    rw [← rpow_mul hn₀.le]
    simpa using rpow_le_rpow_of_exponent_le hn' hb'
  have hm' := hm.trans (le_mul_of_one_le_left (spatialWidth_pos (zero_lt_one.trans_le hn)).le hu)
  have hf := h u hu (rpow_le_rpow_of_exponent_le hn' (min_le_left _ _)) _ ht
  have hz : (clocks (n^B)).real {ω | C*beta n*u^p < |flatIncrement m ω|} ≤
      ((↑(n^B:ℝ≥0):ℝ)⁻¹)^8 := by
    have hm₁ := hf m 0 (by simpa using hm')
    have hm₂ := hf 0 m (by simpa using hm')
    apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add hm₁ hm₂).trans ?_))
    · apply measureReal_mono _ (measure_ne_top _ _)
      intro ω hω
      change C*beta n*u^p < |flatIncrement m ω| at hω
      rcases lt_abs.mp hω with h₁|h₂
      · exact .inl h₁
      exact .inr (by simpa [flatIncrement,flatLevel,freeDrop] using h₂)
    · rw [NNReal.coe_rpow,inv_pow,← rpow_mul_natCast hn₀.le]
      rw [rpow_neg hn₀.le] at hr
      push_cast
      unfold u
      linarith only [hr]
  have hi : NormBound (clocks (n^B)) (flatIncrement m) 8
      (D*(n^B:ℝ≥0) + D*(n^B:ℝ≥0)) :=
    (hl _ (hn.trans ht) m).sub (hl _ (hn.trans ht) 0) (by norm_num)
  have hb₀ := beta_pos n
  apply (hi.on_small_event (measurable_flatIncrement _) (by positivity) (by positivity) hz).mono
  rw [← add_mul,mul_left_comm _ (D+D),inv_mul_cancel₀ ht₀.ne',mul_one]
  linarith only [mul_le_mul_of_nonneg_left hup (mul_pos hC hb₀).le,
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (beta_one_le n) hn') hD.le]

theorem error_one (hρ : StationarySlopes ρ) :
    ∃ B C : ℝ, 1 < B ∧ 0 < C ∧ ∀ᶠ n : ℝ≥0 in atTop, ∀ m : ℕ, (m:ℝ) ≤ spatialWidth n →
      NormBound (coupling ρ (n^B)) (coupledError m) 1 (C*beta n/((n:ℝ)^4)^8) := by
  obtain ⟨c,η,hc,hη,h⟩ := Brownian.relative_width
  obtain ⟨A,hA,ha⟩ := coupled hρ
  let B := 32/η + 1
  have hB : 1 < B := by unfold B; exact lt_add_of_pos_left _ (by positivity)
  refine ⟨B,A/c,hB,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n h hn m hm
  have ht : n ≤ n^B := by simpa using NNReal.rpow_le_rpow_of_exponent_le hn hB.le
  have hn₀ := zero_lt_one.trans_le hn
  have hw := spatialWidth_pos hn₀
  have hT := spatialWidth_pos (hn₀.trans_le ht)
  have hp := NNReal.coe_pos.mpr hn₀
  have hs := h _ ht
  rw [NNReal.coe_rpow,← rpow_sub_one hp.ne',← rpow_mul hp.le,
    show (B-1)*η = ↑(4*8:ℕ) by unfold B; rw [add_sub_cancel_right,div_mul_cancel₀ _ hη.ne']; norm_num,
    rpow_natCast,pow_mul] at hs
  have hb' := beta_pos (n^B)
  apply (ha _ (hn.trans ht) m).mono
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ A * beta (n^B) / spatialWidth (n^B))).trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (A/c)*spatialWidth n * (c*((n:ℝ)^4)^8*(beta (n^B)/spatialWidth (n^B))) := by field_simp
    _ ≤ (A/c)*spatialWidth n * (beta n/spatialWidth n) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = A/c * beta n := by field_simp

end
end KPZ.Delay.Uniform
