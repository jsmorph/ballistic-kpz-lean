module

public import KPZ.Response.ErrorInterpolation
public import KPZ.Response.RelativeWidth

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium Calibration

variable {ρ : ProbabilityMeasure Profile} {ζ δ c η A u : ℝ} {n N R : ℕ}

structure WindowTransfer (ρ : ProbabilityMeasure Profile) (N : ℝ≥0) (R : ℕ) (A B : ℝ) : Prop where
  slope : NormBound (stationaryLaw ρ) (windowSup walk R) 2 A
  flat : NormBound (clocks N) (windowSup flatIncrement R) 2 A
  error : NormBound (coupling ρ N) (windowSup coupledError R) 2 B

/-- The full-window version of (plb-transfer). -/
def FlatTransfer (ρ : ProbabilityMeasure Profile) (ζ : ℝ) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ δ : ℝ, 0 < δ → δ ≤ e → ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (n:ℝ)^(1+ζ) ≤ N → N ≤ n^2 → ∀ R : ℕ,
      0 < R → (R:ℝ) ≤ (n:ℝ)^b * spatialWidth n →
        WindowTransfer ρ N R (C*beta n*(n:ℝ)^δ) (C*beta n/((n:ℝ)^δ)^2)

private theorem coding_rate (hn : 1 ≤ (n:ℝ)) (hnN : n ≤ N)
    (hc : 0 < c) (hη : 0 < η) (hA : 0 < A)
    (hδ : 9*δ ≤ ζ*η) (hN : (n:ℝ)^(1+ζ) ≤ N)
    (h : c*((N:ℝ)/n)^η*(beta N/spatialWidth N) ≤ beta n/spatialWidth n)
    (hR : ((window 0 R).card:ℝ) ≤ 3*(n:ℝ)^δ*spatialWidth n) :
    ((window 0 R).card:ℝ) * (A*beta N/spatialWidth N) ≤
      (3*A/c)*beta n/((n:ℝ)^δ)^8 := by
  have hn₀ := zero_lt_one.trans_le hn
  have hn' : 0 < n := by exact_mod_cast hn₀
  have hw := width_pos_nat hn'
  have hW := width_pos_nat (hn'.trans_le hnN)
  have hb := beta_pos N
  have h₁ : ((n:ℝ)^δ)^9 ≤ ((N:ℝ)/n)^η := by
    rw [← rpow_mul_natCast hn₀.le]
    apply le_trans (rpow_le_rpow_of_exponent_le hn (show δ*(↑(9:ℕ):ℝ) ≤ ζ*η by
      push_cast; linarith))
    rw [rpow_mul hn₀.le]
    apply rpow_le_rpow (by positivity) _ hη.le
    rw [le_div_iff₀ hn₀]
    simpa [rpow_add hn₀,mul_comm] using hN
  have h₂ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hc.le)
    (div_nonneg hb.le hW.le)).trans h
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 3*(n:ℝ)^δ*spatialWidth n * (A*beta N/spatialWidth N) * ((n:ℝ)^δ)^8 := by gcongr
    _ = (3*A/c)*spatialWidth n * (c*((n:ℝ)^δ)^9*(beta N/spatialWidth N)) := by
      field_simp
    _ ≤ (3*A/c)*spatialWidth n * (beta n/spatialWidth n) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by field_simp

private theorem stationary_rate {K : ℝ} (hK : 0 < K) (hn : 1 ≤ (n:ℝ))
    (hu : 1 ≤ u) (hA : 0 < A) (hR : (R:ℝ) ≤ u * spatialWidth n)
    (hw : spatialWidth n ≤ K * beta n ^ 2) :
    A * √(R:ℝ) ≤ A * √K * beta n * u := by
  have hb := beta_pos n
  have hu₀ := zero_lt_one.trans_le hu
  rw [mul_assoc A,mul_assoc A]
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,sq_sqrt hK.le]
  apply hR.trans
  have h₀ : u ≤ u^2 := by nlinarith
  rw [mul_comm _ (u^2)]
  exact mul_le_mul h₀ hw (spatialWidth_pos (by exact_mod_cast
    (zero_lt_one.trans_le hn : (0:ℝ) < n))).le (sq_nonneg _)

theorem IntrinsicCoding.transfer_of_window (h : IntrinsicCoding (stationaryLaw ρ))
    (hρ : StationarySlopes ρ) (hr : RelativeWidthGrowth) (hf : FlatOscillation)
    (hζ : 0 < ζ)
    (hs : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, 1 ≤ u →
      ∀ R : ℕ, 0 < R → (R:ℝ) ≤ u * spatialWidth n →
        NormBound (stationaryLaw ρ) (windowSup walk R) 4 (B*beta n*u)) : FlatTransfer ρ ζ := by
  obtain ⟨A,hA,ha⟩ := h.window_bound
  obtain ⟨B,hB,hb⟩ := hs
  obtain ⟨c,η,hc,hη,he⟩ := hr
  refine ⟨ζ*η/9,by positivity,?_⟩
  intro δ hδ hδ'
  obtain ⟨r,H,hr,hH,hf⟩ := hf δ hδ
  let C := 3*A/c + (B + H)
  have hC : 0 < C := by unfold C; positivity
  have ht := tendsto_natCast_atTop_atTop (R := ℝ≥0)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ha
  refine ⟨min r δ,C,by positivity,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop T,hb,ht.eventually he,ht.eventually hf]
    with n hn hn' hb he hf N hnN hN R hR hR'
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnN' : n ≤ N := by
    refine (Nat.cast_le (α := ℝ)).mp (le_trans ?_ hnN)
    simpa using rpow_le_rpow_of_exponent_le hn₁ (show 1 ≤ 1+ζ by linarith)
  have hnN₀ : (n:ℝ≥0) ≤ N := by exact_mod_cast hnN'
  have hw := (width_pos_nat hn).le
  have hp := (beta_pos n).le
  have hr₁ := hR'.trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hn₁ (min_le_left r δ)) hw)
  have hr₂ := hR'.trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hn₁ (min_le_right r δ)) hw)
  have hcard : ((window 0 R).card:ℝ) ≤ 3*(n:ℝ)^δ*spatialWidth n := by
    rw [window_card]
    push_cast
    linarith only [hr₂,(show (1:ℝ) ≤ R by exact_mod_cast hR)]
  have h₀ := he _ hnN₀
  rw [NNReal.coe_natCast,NNReal.coe_natCast] at h₀
  have h₁ := (hT N (hn'.trans hnN') R).mono (coding_rate hn₁ hnN' hc hη hA
    (by linarith : 9*δ ≤ ζ*η) hnN h₀ hcard)
  have h₂ := hb _ (one_le_rpow hn₁ hδ.le) R hR hr₂
  have h₃ := hf N hnN₀ (by exact_mod_cast hN) R (by simpa using hr₁)
  rw [NNReal.coe_natCast] at h₃
  have h₄ := coupled_error_four hρ h₂ h₃
  have hC' : B + H ≤ C := le_add_of_nonneg_left (by positivity)
  have hC'' : 3*A/c ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨(h₂.down (by norm_num)).mono ?_,(h₃.down (by norm_num)).mono ?_,?_⟩
  · have h' : B ≤ C := le_trans (le_add_of_nonneg_right hH.le) hC'
    gcongr
  · have h' : H ≤ C := le_trans (le_add_of_nonneg_left (by positivity)) hC'
    gcongr
  · apply NormBound.interpolate _ _ (mul_pos hC (beta_pos n)) (by positivity)
    · exact h₁.mono (by gcongr)
    · rw [← add_mul,← add_mul] at h₄
      exact h₄.mono (by gcongr)

theorem IntrinsicCoding.transfer (h : IntrinsicCoding (stationaryLaw ρ))
    (hρ : StationarySlopes ρ) (hd : Diffusive (stationaryLaw ρ))
    (hw : WidthUpper) (hr : RelativeWidthGrowth) (hf : FlatOscillation)
    (hζ : 0 < ζ) : FlatTransfer ρ ζ := by
  obtain ⟨B,hB,hb⟩ := hd.window_four (stationaryLaw_translate hρ)
  obtain ⟨K,hK,hk⟩ := hw
  apply h.transfer_of_window hρ hr hf hζ
  refine ⟨B*√K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hk] with n hn hk u hu R hR hR'
  exact (hb R hR).mono (stationary_rate hK (by exact_mod_cast hn) hu hB hR' hk)

end Response

end
end KPZ
