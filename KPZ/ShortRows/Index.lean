module

public import KPZ.ShortRows.Levels

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields

namespace Recipe

def count (D : ℝ) (K : ℕ) : ℕ := 2*K*(4*⌈D⌉₊*K+5)

variable {D α c η : ℝ} (P : Recipe D)

theorem counts_small (hη : 0 < η) :
    ∀ᶠ K : ℕ in atTop, (1+count D K : ℝ)*(P.C*exp (-base K)) ≤ η := by
  have hc := zero_lt_one.trans_le P.constant
  filter_upwards [eventually_ge_atTop (1:ℕ), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    ((11+8*(⌈D⌉₊:ℝ))*P.C/η)] with K hk ht
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk'
  have he : exp (-base K) = ((K:ℝ)^10)⁻¹ := by
    rw [exp_neg,base,show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hk₀]
  have hu : (1+count D K:ℝ) ≤ (11+8*(⌈D⌉₊:ℝ))*K^2 := by
    unfold count
    push_cast
    nlinarith only [hk']
  rw [he,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have hl := (div_le_iff₀' hη).mp ht
  calc
    _ ≤ (11+8*(⌈D⌉₊:ℝ))*K^2*P.C := mul_le_mul_of_nonneg_right hu hc.le
    _ ≤ η*K^3 := by linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (K:ℝ))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk' (by decide : 3 ≤ 10)) hη.le

theorem charge_formula {K : ℕ} (hk : 1 ≤ K) :
    P.charge K = P.C*(base K)^((P.p*3)*(P.p*3)*P.p) := by
  have h₀ : 0 ≤ base K := by
    unfold base
    exact mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast hk))
  have h₁ {x : ℝ} (hx : 0 ≤ x) : P.next x = x^(P.p*3) := by
    rw [next,rpow_mul hx,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast]
  change P.C*(P.next (P.next (base K)))^P.p = _
  rw [h₁ h₀,h₁ (rpow_nonneg h₀ _),← rpow_mul h₀,← rpow_mul h₀]

theorem charge_small (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ K : ℕ in atTop, P.charge K ≤ c*(K:ℝ)^α := by
  let p := (P.p*3)*(P.p*3)*P.p
  have hC := zero_lt_one.trans_le P.constant
  have h₁ : 0 < c/(P.C*10^p) := by positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop p hα).def h₁)] with K hk h
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (rpow_nonneg (log_nonneg hk') _),
    abs_of_nonneg (rpow_nonneg (zero_le_one.trans hk') _)] at h
  rw [P.charge_formula hk,base,mul_rpow (by norm_num) (log_nonneg hk'),← mul_assoc]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  exact (mul_comm _ _).le.trans h

theorem log_le {K : ℕ} (hk : 1 ≤ K) (hK : 20 ≤ base K)
    {r s : ℝ≥0} (hs : 0 < s) (hu : (r:ℝ) ≤ 2*K*s) :
    log (2+(r:ℝ)/s) ≤ base K := by
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk'
  have hh : (r:ℝ)/s ≤ 2*K := (div_le_iff₀ (NNReal.coe_pos.mpr hs)).mpr hu
  have hi := Real.log_le_log (by positivity : 0 < 2+(r:ℝ)/s)
    (show 2+(r:ℝ)/s ≤ 4*K by linarith)
  rw [Real.log_mul (by norm_num) hk₀.ne'] at hi
  unfold base at hK ⊢
  linarith only [hi,hK,log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))]

end Recipe

end
end KPZ.ShortRows
