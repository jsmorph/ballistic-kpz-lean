module

public import KPZ.Fields.WindowUpper
public import KPZ.Fields.LocalKernel

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

theorem cell_exponential {m : ℝ≥0 → ℕ} (h : Crossing m) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ,
      (clocks t).real {ω | beta t * u ≤ (cellMax (m t) 0 ω : ℝ) - speed*t} ≤
        K * exp (-u) := by
  obtain ⟨K,hK,h⟩ := h.bound zero_le_one
  refine ⟨K * exp 2,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t h ht u
  have hb := beta_pos t
  have hq := (one_div_pos.mpr hb).le
  have hi := cellWeight_integrable h.1 0 hq t
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le) hi (exp u)
  have hc : centeredMGF (1/beta t) (t+t) ≤ exp 2 := by
    apply (centeredMGF_le hq (add_pos ht ht)).trans
    apply exp_monotone
    rw [NNReal.coe_add]
    have hh := normalizedPressure_le ht
    unfold normalizedPressure at hh
    linarith
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ (hm.trans ((h.2 t).trans (mul_le_mul_of_nonneg_left hc hK.le)))
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  change exp u ≤ exp (1 / beta t * ((cellMax (m t) 0 ω : ℝ) - speed*t))
  rw [exp_le_exp,one_div,le_inv_mul_iff₀ hb]
  exact hω

theorem FanTail.window (h : FanTail) (hg : BetaGrowth) : WindowTail := by
  obtain ⟨K,hK,hk⟩ := cell_exponential (h.crossing hg)
  obtain ⟨C,p,δ,hC,hp,hδ,hh⟩ := h.upper hg
  let A := C+K+1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,max p 1,δ,hA,by positivity,hδ,?_⟩
  filter_upwards [hk,hh] with t hk hh u hu hu'
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add (hh u hu hu') (hk u)).trans ?_))
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [finite_depth t] with ω hd
    intro hn
    by_contra he
    have h₁ : UpperWindow t (C*beta t*u^p) ω := by_contra fun h => he (.inl h)
    have h₂ : (cellMax (windowSize t) 0 ω : ℝ) - speed*t < beta t * u :=
      lt_of_not_ge fun e => he (.inr e)
    apply hn
    intro x hx y hy
    rw [← window_cell] at hx hy
    have hc : (seed x ω : ℝ) ≤ cellMax (windowSize t) 0 ω :=
      Nat.cast_le.mpr (seed_le_cellMax hx ω)
    have hb := beta_pos t
    have hu₀ := zero_lt_one.trans_le hu
    rw [abs_le]
    constructor
    · have hm : beta t * u ≤ A * beta t * u^max p 1 := by
        have hr := rpow_le_rpow_of_exponent_le hu (le_max_right p 1)
        rw [rpow_one] at hr
        exact mul_le_mul (le_mul_of_one_le_left hb.le (by unfold A; linarith)) hr hu₀.le
          (by positivity)
      unfold Q0
      linarith only [hm,score0_le_seed (hd x) y,h₂,hc]
    · exact (h₁ x hx y hy).le.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (by unfold A; linarith) hb.le)
        (rpow_le_rpow_of_exponent_le hu (le_max_left _ _)) (by positivity) (by positivity))
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold A; linarith) (exp_pos _).le

theorem local_of_point (hg : BetaGrowth) (ha : AngularContraction) (hp : PointTail)
    {q : ℝ} (hq : q < 1) : LocalKernel q :=
  local_kernel (((hp.near ha).fan hg).window hg) hp hq

end
end KPZ.Fields
