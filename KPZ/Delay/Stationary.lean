module

public import KPZ.Delay.Growth
public import KPZ.Brownian.Exchange

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Real Calibration Fields Equilibrium Brownian

variable {ρ : ProbabilityMeasure Profile} {n m : ℕ} {t : ℝ≥0} {A B : ℝ}

theorem mixed (hρ : StationarySlopes ρ) (h : WindowTransfer ρ t m A B) :
    flatSecond t (flatLevel 0) m ≤ varianceAt ρ m + 8*A*B := by
  have hm : (m:ℤ) ∈ window 0 m := by simp
  have h₀ : (0:ℤ) ∈ window 0 m := by simp
  have hp := h.mixed hρ hm hm h₀ (Finset.singleton_nonempty (0:ℤ))
    (z := fun _ => 0) (fun _ _ => h₀) (p := fun _ => 0) (by simp)
  simp only [priceGap,pricedMax,Finset.sup'_singleton,Function.comp_apply,add_zero,
    Pi.sub_apply,Response.increment,walk_zero,zero_sub,← sq,neg_sq] at hp
  change |varianceAt ρ m - flatSecond t (flatLevel 0) m| ≤ 8*A*B at hp
  linarith [(abs_le.mp hp).1]

theorem compare (hρ : StationarySlopes ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ spatialWidth n →
      spatialWidth n ≤ 2*m → flatSecond (n^2:ℕ) (flatLevel 0) m ≤ 2 * varianceAt ρ m := by
  obtain ⟨K,hK,hk⟩ := lower_second hρ
  obtain ⟨e,he,h⟩ := transfer hρ (show (0:ℝ) < 1 by norm_num)
  obtain ⟨b,C,hb,hC,h⟩ := h e he le_rfl
  have he' := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,eventually_ge_atTop 1,he'.eventually_ge_atTop (8*C^2*K)]
    with n h hn hn' m hm hm' hw
  have hn₀ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₁ : 0 < (n:ℝ) := by linarith
  have h₁ := h (n^2) (by rw [show (1:ℝ)+1 = 2 by norm_num,rpow_two,Nat.cast_pow]) le_rfl m hm
    (hm'.trans (le_mul_of_one_le_left (width_pos_nat hn).le (one_le_rpow hn₀ hb.le)))
  have h₂ := hk n (by exact_mod_cast hn) m hm hw (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h₃ : 8*C^2*K ≤ (n:ℝ)^e := hn'
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Brownian.nonneg ρ m)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8*C^2 by positivity)
  have h₆ : 8*(C*beta n*(n:ℝ)^e) * (C*beta n/((n:ℝ)^e)^2) ≤ varianceAt ρ m := by
    field_simp
    linarith only [h₄,h₅]
  linarith only [mixed hρ h₁,h₆]

theorem stationary (hρ : StationarySlopes ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 2 ≤ m → (m:ℝ) ≤ spatialWidth n →
      spatialWidth n ≤ 2*m → (m:ℝ) ≤ 16*constant*(log n)^2 * varianceAt ρ m := by
  filter_upwards [flat_growth,compare hρ] with n hn hc m hm hw hw'
  have h := mul_le_mul_of_nonneg_left (hc m (by omega) hw hw')
    (show 0 ≤ 8*constant*(log n)^2 by have := constant_pos; positivity)
  linarith only [hn m hm hw,h]

end
end KPZ.Delay
