module

public import KPZ.Delay.Uniform.Power

@[expose] public section

namespace KPZ.Delay.Uniform

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Response Equilibrium
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {ω : Slice} {t n s T : ℝ≥0} {m M U L H : ℕ}
  {x y d : ℤ} {p q : History} {A B C D ε u r δ η : ℝ}

open KPZ.Brownian (varianceAt)

theorem compare (hρ : StationarySlopes ρ)
    (h₁ : NormBound (coupling ρ T) (coupledError m) 1 (A/u^8))
    (h₂ : NormBound (stationaryLaw ρ) (walk m) 4 B)
    (h₃ : NormBound (clocks T) (flatIncrement m) 4 C)
    (hA : 0 < A) (hu : 0 < u) (hb : B+C ≤ A*u) :
    |varianceAt ρ m - flatSecond T (flatLevel 0) m| ≤ A^2/u := by
  let X := walk m ∘ coupledSlopes
  let Y := flatIncrement m ∘ coupledFlat
  have hx : NormBound (coupling ρ T) X 4 B := h₂.comp (coupledSlopes_law hρ T)
  have hy : NormBound (coupling ρ T) Y 4 C := h₃.comp (coupledFlat_law ρ T)
  have he : NormBound (coupling ρ T) (X-Y) 2 (A/u^2) :=
    h₁.interpolate ((hx.sub hy (by norm_num)).mono hb) hA hu
  have hp : NormBound (coupling ρ T) (X+Y) 2 (A*u) :=
    ((hx.add hy (by norm_num)).mono hb).down (by norm_num)
  have hi (ω : Slice) : (flatLevel 0 ω - flatLevel m ω)^2 = (flatIncrement m ω)^2 := by
    unfold flatIncrement
    ring
  unfold flatSecond
  simp_rw [hi]
  change |(∫ x, walk m x ^ 2 ∂stationaryLaw ρ) - _| ≤ _
  rw [← integral_preserving (coupledSlopes_law hρ T)
      (show Measurable (fun x => walk m x ^ 2) by fun_prop),
    ← integral_preserving (coupledFlat_law ρ T)
      (show Measurable (fun x => flatIncrement m x ^ 2) by fun_prop)]
  change |(∫ x, X x ^ 2 ∂coupling ρ T) - ∫ x, Y x ^ 2 ∂coupling ρ T| ≤ _
  rw [← integral_sub (hx.down (by norm_num : (2:ℝ≥0∞) ≤ 4)).square_integral.1
    (hy.down (by norm_num : (2:ℝ≥0∞) ≤ 4)).square_integral.1]
  have hh := (he.mul hp).mean le_rfl
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply] at hh
  simp_rw [sq_sub_sq,mul_comm (X _ + Y _)]
  exact hh.trans_eq (by field_simp)

theorem comparison (hρ : StationarySlopes ρ) :
    ∃ B C : ℝ, 1 < B ∧ 0 < C ∧ ∀ᶠ n : ℝ≥0 in atTop, ∀ m : ℕ, (m:ℝ) ≤ spatialWidth n →
      |varianceAt ρ m - flatSecond (n^B) (flatLevel 0) m| ≤ C/(n:ℝ)^2 := by
  obtain ⟨B,A,hB,hA,ha⟩ := error_one hρ
  obtain ⟨C,hC,hc⟩ := flat_four hB.le
  obtain ⟨D,hD,hd⟩ := stationary_four hρ
  let L := A+D+C
  have hL : 0 < L := by unfold L; positivity
  have hb₁ := beta_pos 1
  refine ⟨B,(L*beta 1)^2,hB,by positivity,?_⟩
  filter_upwards [ha,hc,eventually_ge_atTop 1] with n ha hc hn m hm
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hb := beta_pos n
  have hN : D*beta n+C*beta n*(n:ℝ) ≤ L*beta n*(n:ℝ)^4 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ hn' (show 1 ≤ 4 by decide)) (mul_pos hL hb).le)
    unfold L
    linarith only [le_mul_of_one_le_right (mul_pos hD hb).le hn',
      show 0 ≤ A*beta n*(n:ℝ) by positivity]
  have hh := (ha _ hm).mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show A ≤ L by unfold L; linarith) hb.le) (by positivity))
  apply (compare hρ hh (hd _ hn _ hm) (hc _ hm) (by positivity) (by positivity) hN).trans
  have ht : beta n ≤ (n:ℝ)*beta 1 := by simpa using beta_scale_upper zero_lt_one hn
  have he := pow_le_pow_left₀ (mul_pos hL hb).le (mul_le_mul_of_nonneg_left ht hL.le) 2
  exact (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ)^4)).trans_eq
    (by field_simp)

end
end KPZ.Delay.Uniform
