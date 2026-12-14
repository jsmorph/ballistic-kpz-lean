module

public import KPZ.Fields.Regularity
public import KPZ.Fields.MeanBounds
public import KPZ.Spread.Theorem

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Contact
open Calibration Real Spread

variable {κ C A α : ℝ} {t : ℝ≥0}

theorem seed_abs_mean (ht : 0 < t) :
    (∫ ω, |(seed 0 ω:ℝ) - speed*t| ∂clocks t) ≤
      speed*t - mean t + 2*beta t*exp 1 := by
  let Z (ω : Slice) := exp (1/beta t * ((seed 0 ω : ℝ) - speed*t))
  have hb := beta_pos t
  have hZ : Integrable Z (clocks t) := seed_centered_integrable (one_div_pos.mpr hb).le _
  have hi := seed_integrable t 0
  have hh : (∫ ω, |(seed 0 ω:ℝ) - speed*t| ∂clocks t) ≤
      ∫ ω, speed*t - (seed 0 ω:ℝ) + 2*beta t*Z ω ∂clocks t := by
    apply integral_mono (hi.sub (integrable_const _)).abs
      (((integrable_const _).sub hi).add (hZ.const_mul _))
    intro ω
    have hz : (seed 0 ω : ℝ) - speed*t ≤ beta t * Z ω := by
      rw [← div_le_iff₀' hb]
      unfold Z
      rw [one_div,← div_eq_inv_mul]
      linarith [add_one_le_exp (((seed 0 ω : ℝ) - speed*t) / beta t)]
    simp only [Pi.add_apply,Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith only [hz,mul_pos hb (show 0 < Z ω from exp_pos _)]
  rw [integral_add (f := fun ω => speed*t - (seed 0 ω:ℝ)) ((integrable_const _).sub hi) (hZ.const_mul _),
    integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,integral_const_mul] at hh
  exact hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (seed_cost_mgf ht) (by positivity)))

theorem concentration_deficit (h : Concentration κ C)
    (ht : 2 ≤ (t : ℝ)) (hA : 0 ≤ A) :
    A*(1-C*(1+2*A)*(t:ℝ)^(-κ/2)) ≤ speed*t - mean t + 2*beta t*exp 1 := by
  have ht₀ := NNReal.coe_pos.mp (by linarith : 0 < (t:ℝ))
  have hh := h t ht (speed*t-A) (2*A) (by positivity)
  rw [dual_event t (fun n => speed*t-A ≤ (n:ℝ) ∧ (n:ℝ) ≤ speed*t-A + 2*A)] at hh
  have hu := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((seed_integrable t 0).sub (integrable_const (speed*t))).abs A
  apply le_trans _ (hu.trans (seed_abs_mean ht₀))
  apply mul_le_mul_of_nonneg_left _ hA
  rw [sub_le_iff_le_add]
  apply le_trans _ (add_le_add le_rfl hh)
  apply le_trans _ (measureReal_union_le _ _)
  rw [← probReal_univ (μ := clocks t)]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω _
  rcases le_or_gt A |(seed 0 ω:ℝ) - speed*t| with h₁|h₁
  · exact Or.inl h₁
  exact Or.inr (by simp only [Set.mem_ofPred_eq]; constructor <;> linarith [abs_lt.mp h₁])

theorem power_deficit (h : Concentration κ C) (hk : 0 < κ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ≥0 in atTop,
      c*(t:ℝ)^(κ/2) ≤ speed*t - mean t + 2*beta t*exp 1 := by
  let c := 1/(8*C)
  have hc : 0 < c := by unfold c; positivity
  have hl := NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hl.eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (half_pos hk)).comp hl).eventually_ge_atTop (4*C)] with t ht hh
  change 2 ≤ (t:ℝ) at ht
  have hp : 0 < (t:ℝ) := by linarith
  let X := (t:ℝ)^(κ/2)
  have hX : 0 < X := by unfold X; positivity
  change 4*C ≤ X at hh
  apply le_trans _ (concentration_deficit h ht (mul_pos hc hX).le)
  rw [neg_div,rpow_neg hp.le,← div_eq_mul_inv]
  have ha : C*(1+2*(c*X)) / X ≤ 1/2 := by
    rw [div_le_iff₀ hX]
    have he : c*(8*C) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,congrArg (· * X) he]
  change c/2*X ≤ c*X*(1-C*(1+2*(c*X))/X)
  linarith only [mul_le_mul_of_nonneg_left ha (mul_pos hc hX).le]

def MeanBound (α : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ i : ℕ in atTop,
    speed*2^i - mean (2^i) ≤ D*amplitude α i

theorem initial_growth (hs : Separation.PowerSeparated) :
    ∃ η : ℝ, 0 < η ∧ ∀ α : ℝ, MeanBound α → Initial α η := by
  obtain ⟨κ,C,_,hk,hC,_,hh,_⟩ := hs.spread
  obtain ⟨c,hc,h⟩ := power_deficit hh hk hC
  refine ⟨κ/2,half_pos hk,?_⟩
  rintro α ⟨D,hD,hb⟩
  refine ⟨c/(D+2*exp 1),by positivity,?_⟩
  filter_upwards [hb,(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ≥0) < 2)).eventually h] with i hi h
  push_cast at h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [h,hi,mul_le_mul_of_nonneg_right (beta_le_amplitude α i) (exp_pos 1).le]

end Contact

end
end KPZ.Fields
