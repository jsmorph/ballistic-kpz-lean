module

public import KPZ.Fields.EscapeStep

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals Real

variable {ρ : ProbabilityMeasure Profile} {K : ℝ≥0} {θ δ p C : ℝ}

theorem slow_factor (hK : 1 < K) (hp : 0 < p) (hδ : 0 < δ) :
    ∃ θ : ℝ, 1 < θ ∧ θ ≤ (K : ℝ)^δ ∧ θ^p ≤ 3/2 := by
  have h₁ := one_lt_rpow (show (1:ℝ) < K by exact_mod_cast hK) hδ
  have h₂ := one_lt_rpow (by norm_num : (1:ℝ) < 3/2) (one_div_pos.mpr hp)
  refine ⟨_,lt_min h₁ h₂,min_le_left _ _,?_⟩
  apply (rpow_le_rpow (zero_le_one.trans (lt_min h₁ h₂).le) (min_le_right _ _) hp.le).trans_eq
  rw [← rpow_mul (by norm_num : (0:ℝ) ≤ 3/2),one_div_mul_cancel hp.ne',rpow_one]

private theorem propagate (hK : 1 < K) (hθ : 1 < θ) (hθ' : θ ≤ (K : ℝ)^δ)
    (hC : 0 < C) {P : ℝ≥0 → ℝ → ℝ} {F : ℝ → ℝ} (hF : Tendsto F atTop (𝓝 0))
    (h : ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
      P t u ≤ C*exp (-u) + P (K*t) (θ*u) ∧ P t u ≤ F u) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
      P t u ≤ B * exp (-u) := by
  let B := C/(1-exp (1-θ))
  have h₁ : 0 < 1-exp (1-θ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hB := div_pos hC h₁
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have hs (t : ℝ≥0) (ht : T ≤ t) (u : ℝ) (hu : 1 ≤ u) (hu' : u ≤ (t:ℝ)^δ) :
      P t u - B*exp (-u) ≤ P (K*t) (θ*u) - B*exp (-(θ*u)) := by
    have he : exp (-(θ*u)) ≤ exp (1-θ) * exp (-u) := by
      rw [← exp_add,exp_le_exp]
      linarith only [mul_nonneg (sub_nonneg.mpr hθ.le) (sub_nonneg.mpr hu)]
    have hb : B*(1-exp (1-θ)) = C := div_mul_cancel₀ _ h₁.ne'
    linarith only [(hT t ht u hu hu').1,mul_le_mul_of_nonneg_left he hB.le,
      congrArg (· * exp (-u)) hb]
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht u hu hu'
  have hu₀ := zero_lt_one.trans_le hu
  have h₂ (n : ℕ) : ∃ s : ℝ≥0, T ≤ s ∧ 1 ≤ θ^n*u ∧ θ^n*u ≤ (s : ℝ)^δ ∧
      P t u - B*exp (-u) ≤ P s (θ^n*u) - B*exp (-(θ^n*u)) := by
    induction n with
    | zero => exact ⟨t,ht,by simpa,by simpa,by simp⟩
    | succ n ih =>
      obtain ⟨s,ht,hv,hv',hh⟩ := ih
      rw [pow_succ',mul_assoc]
      refine ⟨K*s,ht.trans (le_mul_of_one_le_left (by positivity) hK.le),
        one_le_mul_of_one_le_of_one_le hθ.le hv,?_,hh.trans (hs s ht _ hv hv')⟩
      rw [NNReal.coe_mul,mul_rpow K.coe_nonneg s.coe_nonneg]
      exact mul_le_mul hθ' hv' (zero_le_one.trans hv) (by positivity)
  rw [← sub_nonpos]
  apply ge_of_tendsto' (hF.comp ((tendsto_pow_atTop_atTop_of_one_lt hθ).atTop_mul_const hu₀))
  intro n
  obtain ⟨s,ht,hv,hv',hh⟩ := h₂ n
  exact hh.trans ((sub_le_self _ (mul_pos hB (exp_pos _)).le).trans (hT s ht _ hv hv').2)

theorem escape_eventually (hπ : StationarySlopes ρ) (ha : AngularContraction)
    (hc : CenteredTail) (hg : BetaGrowth) (hs : SuperlinearLoss) :
    ∃ C p δ : ℝ, 1 ≤ C ∧ 0 < p ∧ 0 < δ ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
        (joint hπ).real (escape t 0 (C*u^p)) ≤ C*exp (-u) := by
  obtain ⟨K,hK,H,C,D,p,η,δ,hH,hC,_,hp,hη,hδ,h⟩ := escape_recursion hπ ha hc hg hs
  obtain ⟨θ,hθ,hθ',hθ''⟩ := slow_factor hK hp hδ
  let F := fun u : ℝ => C * exp (-u) + D/(H*u^p)^η
  let P := fun t : ℝ≥0 => fun u : ℝ => (joint hπ).real (escape t 0 (H*u^p))
  have hH' := zero_lt_one.trans_le hH
  have hF : Tendsto F atTop (𝓝 0) := by
    have h₁ := tendsto_exp_neg_atTop_nhds_zero.const_mul C
    have h₂ := ((tendsto_rpow_atTop hη).comp
      ((tendsto_rpow_atTop hp).const_mul_atTop hH')).const_div_atTop D
    simpa [F,Function.comp_def] using h₁.add h₂
  have hh : ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
      P t u ≤ 3*C*exp (-u) + P (K*t) (θ*u) ∧ P t u ≤ F u := by
    filter_upwards [h] with t h u hu hu'
    obtain ⟨h₁,h₂⟩ := h u hu hu'
    refine ⟨h₁.trans (add_le_add le_rfl (measureReal_mono (escape_mono _ _ ?_)
      (measure_ne_top _ _))),h₂⟩
    rw [mul_rpow (zero_le_one.trans hθ.le) (zero_le_one.trans hu),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ'' hH'.le)
      (rpow_nonneg (zero_le_one.trans hu) _)
  obtain ⟨B,_,hb⟩ := propagate hK hθ hθ' (by positivity) hF hh
  refine ⟨max H B,p,δ,hH.trans (le_max_left _ _),hp,hδ,?_⟩
  filter_upwards [hb] with t h u hu hu'
  apply le_trans _ ((h _ hu hu').trans (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (exp_pos _).le))
  exact measureReal_mono (escape_mono _ _ (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (rpow_nonneg (zero_le_one.trans hu) _))) (measure_ne_top _ _)

theorem large_parameter {T t : ℝ≥0} {u P : ℝ} (hδ : 0 < δ) (hP : 1/δ ≤ P)
    (hu : 1 ≤ u) (hr : ¬(T ≤ t ∧ u ≤ (t : ℝ)^δ)) :
    (t : ℝ) ≤ ((T : ℝ)+1)*u^P := by
  have hu₀ := zero_lt_one.trans_le hu
  have hu₁ := one_le_rpow hu ((one_div_pos.mpr hδ).le.trans hP)
  rcases le_or_gt T t with h₁|h₁
  · have h₂ : (t : ℝ)^δ < u := lt_of_not_ge fun h' => hr ⟨h₁,h'⟩
    have he := rpow_le_rpow (by positivity) h₂.le (by positivity : 0 ≤ 1/δ)
    rw [← rpow_mul t.coe_nonneg,mul_one_div_cancel hδ.ne',rpow_one] at he
    exact (he.trans (rpow_le_rpow_of_exponent_le hu hP)).trans
      (le_mul_of_one_le_left (by positivity) (by simp))
  exact ((NNReal.coe_le_coe.mpr h₁.le).trans (by linarith : (T : ℝ) ≤ T+1)).trans
    (le_mul_of_one_le_right (by positivity) hu₁)

theorem optimizer_tail (hπ : StationarySlopes ρ) (ha : AngularContraction)
    (hc : CenteredTail) (hg : BetaGrowth) (hs : SuperlinearLoss) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ x : ℤ, ∀ u : ℝ, 1 ≤ u →
      (joint hπ).real (escape t x (C*u^p)) ≤ C * exp (-u) := by
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := escape_eventually hπ ha hc hg hs
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  let D := max C ((maxSpeed*((T : ℝ)+1)+1)*speed)
  let P := max p (max 1 (1/δ))
  have hD : 1 ≤ D := hC.trans (le_max_left _ _)
  have hP : 0 < P := hp.trans_le (le_max_left _ _)
  refine ⟨D,P,zero_lt_one.trans_le hD,hP,?_⟩
  intro t ht x u hu
  have ht₀ := zero_lt_one.trans_le ht
  have hu₀ := zero_lt_one.trans_le hu
  have hv := maxSpeed_pos
  by_cases hr : T ≤ t ∧ u ≤ (t:ℝ)^δ
  · apply (escape_shift hπ t x _).trans
    apply le_trans _ ((hT t hr.1 _ hu hr.2).trans (mul_le_mul_of_nonneg_right
      (show C ≤ D from le_max_left _ _) (exp_pos _).le))
    exact measureReal_mono (escape_mono _ _ (mul_le_mul (le_max_left _ _)
      (rpow_le_rpow_of_exponent_le hu (le_max_left _ _)) (by positivity)
      (zero_le_one.trans hD))) (measure_ne_top _ _)
  have hh := large_parameter hδ (show 1/δ ≤ P from
    (le_max_right _ _).trans (le_max_right _ _)) hu hr
  apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le hD)
  apply escape_coarse hπ ht₀
  have h₁ : u ≤ u^P := by
    simpa using rpow_le_rpow_of_exponent_le hu
      (show (1 : ℝ) ≤ P from (le_max_left _ _).trans (le_max_right _ _))
  have h₂ := (div_le_iff₀ speed_pos).mp (spatialWidth_lower ht)
  have h₃ : 1 ≤ speed*(maxSpeed*spatialWidth t) := by
    linarith only [h₂,beta_one_le t,le_mul_of_one_le_left
      (mul_pos speed_pos (spatialWidth_pos ht₀)).le maxSpeed_one]
  have h₄ : maxSpeed*t+u ≤ (maxSpeed*((T : ℝ)+1)+1)*u^P := by
    linarith only [h₁,mul_le_mul_of_nonneg_left hh hv.le]
  apply (h₄.trans (le_mul_of_one_le_right (by positivity) h₃)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (maxSpeed*((T : ℝ)+1)+1)*speed ≤ D from le_max_right _ _) (by positivity))
    (mul_pos hv (spatialWidth_pos ht₀)).le)
  exact le_of_eq (by ring)

end
end KPZ.Fields
