module

public import KPZ.PressureBlocks.WeightTest
public import KPZ.TiltSeries

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

theorem tilt_cost {t : ℝ≥0} {r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (x y : ℤ) (p : ℝ) :
    (clocks t).real (offer t x y r) * (p*|(y:ℝ)-x|) ≤
      (tiltSpeed p-speed)*t + B t 0 + beta t * exp 1 + r := by
  rw [offer_prob,← Int.cast_sub,← Int.cast_abs]
  let j := |y-x|
  let E := offer t 0 j r
  let Z := fun ω : Slice => exp (1/beta t * ((seed 0 ω:ℝ)-speed*t))
  have he : MeasurableSet E := offer_measurable _ _ _ _
  have hb := beta_pos t
  have hi : Integrable Z (clocks t) := seed_centered_integrable (one_div_pos.mpr hb).le _
  have ha : Integrable (fun ω => tilted p 0 ω - score0 0 0 ω) (clocks t) :=
    (tilted_integrable p 0 t).sub (score0_integrable t 0 0)
  have haa : Integrable (fun ω => tilted p 0 ω - score0 0 0 ω + beta t * Z ω) (clocks t) :=
    ha.add (hi.const_mul _)
  have h : (∫ ω, E.indicator (fun _ => p*j) ω ∂clocks t) ≤
      ∫ ω, tilted p 0 ω - score0 0 0 ω + beta t * Z ω + r ∂clocks t := by
    apply integral_mono_ae ((integrable_const _).indicator he)
      (haa.add (integrable_const _))
    filter_upwards [finite_depth t] with ω hd
    simp only [Pi.add_apply]
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_mem hw]
      obtain ⟨D,k,⟨w,hp,hj,hk⟩,hc⟩ := hw
      have hh : tiltScore p w ≤ tilted p 0 ω :=
        (hp.le_tiltBest p).trans ((hd 0).le_tilted p _)
      rw [endpoint_disp,zero_add] at hj
      rw [tiltScore,hj] at hh
      have hZ : (seed 0 ω:ℝ)-speed*t ≤ beta t * Z ω := by
        rw [← div_le_iff₀' hb]
        unfold Z
        rw [one_div,← div_eq_inv_mul]
        linarith [add_one_le_exp (((seed 0 ω:ℝ)-speed*t)/beta t)]
      linarith only [hh,hZ,hc,score0_le_seed (hd 0) 0,
        Nat.cast_le (α := ℝ) |>.mpr hk]
    rw [Set.indicator_of_notMem hw]
    have h₁ : score0 0 0 ω ≤ tilted p 0 ω := by
      cases hs : passageScore 0 0 ω using WithBot.recBotCoe with
      | bot => simpa [score0,hs] using (hd 0).tilted_nonneg p
      | coe k => rw [score0_eq hs]; simpa using tilt_from_point p (hd 0) hs
    exact add_nonneg (add_nonneg (sub_nonneg.mpr h₁) (mul_pos hb (exp_pos _)).le) hr
  rw [integral_indicator_const _ he,smul_eq_mul,
    integral_add haa (integrable_const _),
    integral_add ha (hi.const_mul _),integral_sub (tilted_integrable _ _ _)
      (score0_integrable _ _ _),score0_mean,sub_zero,integral_const_mul,
    integral_const,probReal_univ,one_smul,← tiltMean] at h
  have hZ : (∫ ω, Z ω ∂clocks t) ≤ exp 1 := seed_cost_mgf ht
  apply h.trans
  linarith only [tiltMean_le p t,mul_le_mul_of_nonneg_left hZ hb.le]

theorem tilt_width {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    tiltSpeed (a/(t*width (a/t))) ≤ speed + a/t := by
  let v := width (a/t)
  have hp := div_pos ha ht
  have hv : 0 < v := width_pos hp
  rw [tiltSpeed_eq]
  apply dual_le_of_interior
  intro x hx
  have he : a/(t*v) * v = a/t := by
    rw [← div_div,div_mul_cancel₀ _ hv.ne']
  rcases le_or_gt x v with h|h
  · exact add_le_add (profile_upper hx.le)
      ((mul_le_mul_of_nonneg_left h (by positivity)).trans he.le)
  have hx' := (le_abs_self x).trans hx.le
  have hu : a/t ≤ loss 1 := by
    by_contra! hu
    have hv' : v = 1 := width_one hu.le
    linarith
  have hl : loss v = a/t := loss_width hp.le hu
  have hs := (div_le_div_iff₀ hv (hv.trans h)).mp (loss_secant hv h.le hx')
  rw [hl,← he,mul_right_comm] at hs
  have hh := le_of_mul_le_mul_right hs hv
  rw [loss] at hh
  change profile x + a/(t*v)*x ≤ _
  linarith

namespace Failure

variable {α ρ : ℝ} (F : Failure α ρ)

theorem dual_bound : tiltSpeed (F.a/F.W) ≤ speed + F.a/F.t := tilt_width F.a_pos F.t_pos

theorem off_axis {s : ℕ} (hs : 0 < s) (hs' : s < F.m) (hk : exp 1 ≤ F.K) (x y : ℤ) :
    (clocks s).real (offer s x y (9*F.a)) * |(y:ℝ)-x| ≤ 12*F.W := by
  have hs0 : (0:ℝ≥0) < s := by exact_mod_cast hs
  have hs1 : ((s:ℝ≥0):ℝ) ≤ F.t := by
    rw [NNReal.coe_natCast,t]
    exact_mod_cast hs'.le
  have ha := F.a_pos
  have hb : B s 0 ≤ F.a := by
    apply (F.earlier _ hs hs' _ ?_).trans
    · exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) hs1 F.alpha.le) F.A_pos.le
    rw [Int.cast_zero,abs_zero]
    have hp := F.A_pos
    exact mul_nonneg (mul_nonneg F.rho.le (Nat.cast_nonneg _)) (width_mem (by positivity)).1
  have hβ : beta s * exp 1 ≤ F.a := by
    rw [mul_comm]
    exact (mul_le_mul hk (beta_mono hs0 (by exact_mod_cast hs'.le))
      (beta_pos _).le F.K_pos.le).trans F.beta_le
  have ht : (tiltSpeed (F.a/F.W)-speed)*((s:ℝ≥0):ℝ) ≤ F.a := by
    apply (mul_le_mul (show tiltSpeed (F.a/F.W)-speed ≤ F.a/F.t by linarith [F.dual_bound])
      hs1 (NNReal.coe_nonneg _) F.price_pos.le).trans
    exact (div_mul_cancel₀ _ F.t_pos.ne').le
  have h := tilt_cost hs0 (show 0 ≤ 9*F.a by positivity) x y (F.a/F.W)
  rw [← mul_assoc,mul_comm _ (F.a/F.W),mul_assoc] at h
  apply le_of_mul_le_mul_left _ (div_pos F.a_pos F.W_pos)
  rw [mul_left_comm _ 12,div_mul_cancel₀ _ F.W_pos.ne']
  linarith only [h,ht,hb,hβ]

end Failure

end
end KPZ.PressureBlocks
