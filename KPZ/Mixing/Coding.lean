module

public import KPZ.Mixing.Second

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Response Equilibrium Real

variable {ρ : ProbabilityMeasure Profile} {s : ℝ≥0}

private theorem extended {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {C A p δ : ℝ} {m : ℕ}
    (hC : 0 < C) (hA : 0 < A) (hδ : 0 < δ) (hp : p ≤ m) (hm : 4/δ+2 ≤ m)
    (hX : ∀ z, 0 ≤ X z) (hh : NormBound μ X 2 (A*(s:ℝ)^2*beta s))
    (h : ∀ u : ℝ, 1 ≤ u → u ≤ (s:ℝ)^δ →
      μ.real {z | C*u^p*beta s < X z} ≤ C*exp (-u)) :
    ∀ u : ℝ, 1 ≤ u → μ.real {z | u^(m:ℝ)*((1+C)*beta s) < |X z|} ≤
      (C*(Nat.factorial (m+2):ℝ)+A^2)/u^(m+2) := by
  intro u hu
  have hu' := zero_lt_one.trans_le hu
  have hb := beta_pos s
  rw [add_div]
  rcases le_or_gt u ((s:ℝ)^δ) with hs|hs
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply le_trans _ ((h _ hu hs).trans ?_)
    · apply measureReal_mono _ (measure_ne_top _ _)
      intro z hz
      rw [Set.mem_ofPred_eq,abs_of_nonneg (hX z)] at hz
      apply lt_of_le_of_lt _ hz
      rw [← mul_assoc, mul_comm (u^(m:ℝ))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
        (rpow_le_rpow_of_exponent_le hu hp) (by positivity) (by positivity)) hb.le
    rw [exp_neg,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp u hu'.le (m+2))
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  have hh' : NormBound μ X (↑(2:ℕ)) (A*(s:ℝ)^2*beta s) := by simpa using hh
  apply le_trans _ ((hh'.tail (by decide) hb (show 0 < u^m by positivity)).trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro z hz
    rw [Set.mem_ofPred_eq,rpow_natCast] at hz
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hb.le (by linarith)) (by positivity)) hz
  have ht : (s:ℝ)^4 ≤ u^(4/δ) := by
    apply le_trans _ (rpow_le_rpow (by positivity) hs.le (by positivity : 0 ≤ 4/δ))
    rw [← rpow_mul s.coe_nonneg,show δ*(4/δ) = 4 by field_simp]
    norm_num
  have he : (s:ℝ)^4*u^(m+2) ≤ (u^m)^2 := by
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ u^(m+2))).trans
    rw [← rpow_natCast u (m+2),← rpow_add hu',← pow_mul,← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le hu
    push_cast
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = A^2 * ((s:ℝ)^4*u^(m+2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem variation_mean (hρ : StationarySlopes ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ ℓ : ℕ, (ℓ:ℝ) ≤ spatialWidth s →
      ℓ * (∫ z, |gradientGap 0 z| ∂(stationaryLaw ρ).prod (clocks s)) ≤ C*beta s := by
  obtain ⟨A,hA,hh⟩ := variation_two hρ
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := variation_tail hρ
  obtain ⟨m,hm⟩ := exists_nat_ge (max p (4/δ+2))
  obtain ⟨hp',hm'⟩ := max_le_iff.mp hm
  have hm₀ : 0 < m := by exact_mod_cast hp.trans_le hp'
  let B := C*(Nat.factorial (m+2):ℝ)+A^2
  have hB : 0 < B := by unfold B; positivity
  let D := 1 + 2^m*B*shellSum
  have hD : 0 < D := by have := shellSum_pos; unfold D; positivity
  refine ⟨D*(1+C),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with s h hs ℓ hℓ
  obtain ⟨hv,he⟩ := hh s hs ℓ hℓ
  have hx := extended hC hA hδ hp' hm'
    (fun z => by rw [gradientTotal_eq]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _)
    hv (h _ hℓ)
  have hn := norm_of_tail (p := 1) le_rfl (by norm_num) hm₀ (r := m) (by simp)
    (mul_pos (by positivity : 0 < 1+C) (beta_pos s)) hB (measurable_gradientTotal ℓ) hx
  have hle := (le_abs_self _).trans (hn.mean le_rfl)
  rw [he,ENNReal.toReal_one,inv_one,rpow_one] at hle
  rw [mul_assoc D]
  exact hle


/-- The estimate (intrinsic-coding) for the common-clock coupling. -/
theorem coding (hρ : StationarySlopes ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ≥0, 1 ≤ s → ∀ i : ℤ,
      NormBound ((stationaryLaw ρ).prod (clocks s)) (gradientGap i) 1
        (C*beta s/spatialWidth s) := by
  obtain ⟨A,hA,ha⟩ := gap_two hρ
  obtain ⟨B,hB,h⟩ := variation_mean hρ
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (h.and ((spatialWidth_tendsto beta_growth).eventually_ge_atTop 1))
  let C := max (A*(T:ℝ)^2) (2*B)
  have hc : 2*B ≤ C := le_max_right _ _
  refine ⟨C,by linarith,fun s hs i => ?_⟩
  have hw := spatialWidth_pos (zero_lt_one.trans_le hs)
  have h₀ := (ha s hs i).down (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rcases lt_or_ge s T with hst|hst
  · apply h₀.mono
    rw [le_div_iff₀ hw]
    have ht : (s:ℝ) ≤ T := by exact_mod_cast hst.le
    calc
      _ ≤ A*T*T := by gcongr; exact (spatialWidth_le _).trans ht
      _ = A*(T:ℝ)^2 := by ring
      _ ≤ C := le_max_left _ _
      _ ≤ _ := le_mul_of_one_le_right (by linarith) (beta_one_le _)
  obtain ⟨hh,hW⟩ := hT s hst
  let ℓ := ⌊spatialWidth s⌋₊
  have hℓ : 1 ≤ ℓ := Nat.le_floor (by simpa using hW)
  have hℓ' : spatialWidth s ≤ 2*ℓ := by
    have hi : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith [show spatialWidth s < (ℓ:ℝ)+1 from Nat.lt_floor_add_one _]
  refine ⟨h₀.finite,?_⟩
  rw [lpNorm_one_eq_integral_norm h₀.finite.aestronglyMeasurable]
  simp only [Real.norm_eq_abs,gradientGap_mean (stationaryLaw_translate hρ)]
  rw [le_div_iff₀ hw,mul_comm]
  apply (mul_le_mul_of_nonneg_right hℓ' (integral_nonneg (fun _ => abs_nonneg _))).trans
  linarith only [hh ℓ (Nat.floor_le hw.le),mul_le_mul_of_nonneg_right hc (beta_pos s).le]

theorem intrinsic_coding (hρ : StationarySlopes ρ) : IntrinsicCoding (stationaryLaw ρ) := by
  obtain ⟨C,hC,h⟩ := coding hρ
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn using h n (by exact_mod_cast hn)

end
end KPZ.Mixing
