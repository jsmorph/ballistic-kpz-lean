module

public import KPZ.Centered.Points

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

variable {D C A E u r p : ℝ} {t : ℝ≥0} {ω : Slice}

theorem reach_scale :
    ∀ᶠ t : ℝ≥0 in atTop, (t:ℝ)^(1/2:ℝ) ≤ reachRate (1/2)*t := by
  let d := reachRate (1/2)
  have hd : 0 < d := reachRate_pos (by norm_num)
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp ht
  filter_upwards [he.eventually_ge_atTop (1/d),eventually_gt_atTop 0] with t h ht
  change 1/d ≤ (t:ℝ)^(1/2:ℝ) at h
  rw [div_le_iff₀ hd] at h
  have h₁ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t:ℝ)^(1/2:ℝ))
  rw [mul_one,← mul_assoc,← rpow_add (NNReal.coe_pos.mpr ht),add_halves,rpow_one,mul_comm] at h₁
  exact h₁

theorem EveryPair.mono {W : ℤ → ℝ} (hW : Admissible t W) (h : EveryPair t D C ω W) (he : C ≤ E) : EveryPair t D E ω W := by
  intro x y hx hy hz
  have hh := h x y hx hy hz
  exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right he (hW.pos _).le)⟩

private theorem mesh_cost (M : Mesh t D C) (hD : 1 ≤ D) (hE : 1 ≤ E) (hr : 1 ≤ r)
    (hm : (M.I.card:ℝ) ≤ 13*D^r) (u : ℝ) :
    18*exp (-u) + (M.I.card * (E*exp (-u)) +
      (Points M).card * ((Points M).card * (11*exp (-u)))) ≤
      (7500+13*E)*D^(2*r)*exp (-u) := by
  have he := zero_le_one.trans hE
  have hp := one_le_rpow hD (zero_le_one.trans hr)
  have hs := sq_le_sq₀ (Nat.cast_nonneg _) (by positivity) |>.mpr
    ((points_card M).trans (mul_le_mul_of_nonneg_left hm zero_le_two))
  have hb : 1 ≤ (D^r)^2 := one_le_pow₀ hp
  have h₁ : (M.I.card:ℝ) ≤ 13*(D^r)^2 := hm.trans (by nlinarith)
  rw [mul_comm 2 r,rpow_mul (zero_le_one.trans hD),rpow_two]
  linarith only [mul_le_mul_of_nonneg_right hs (exp_pos (-u)).le,
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg he (exp_pos (-u)).le),
    mul_le_mul_of_nonneg_right hb (exp_pos (-u)).le,exp_pos (-u)]

theorem Regime.weighted_uniform (R : Regime) (hw : WindowTail) :
    ∃ C p₀ r δ : ℝ, 1 ≤ C ∧ 1 ≤ p₀ ∧ 1 ≤ r ∧ 0 < δ ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ W, Admissible t W →
      ∀ A p : ℝ, 1 ≤ A → p₀ ≤ p → Concentration t A p W →
      ∀ D u : ℝ, 1 ≤ D → 1 ≤ u → u ≤ (t:ℝ)^δ →
        (clocks t).real {ω | ¬EveryPair t D (C*(A*u^p)) ω W} ≤ C*D^r*exp (-u) := by
  obtain ⟨C,r,hC,hr,hm⟩ := R.mesh hw
  obtain ⟨B,q,δ,hB,hq,hδ,h⟩ := hw
  let E := max 1 B
  have hE : 1 ≤ E := le_max_left _ _
  have hE' : B ≤ E := le_max_right _ _
  let V := max (2*C+1+4*E) (7500+13*E)
  have hv : 2*C+1+4*E ≤ V := le_max_left _ _
  have hv' : 7500+13*E ≤ V := le_max_right _ _
  have h₀ := cone_accuracy zero_le_one (by norm_num : (1/2:ℝ) < 1) zero_lt_one
    (by norm_num : (1/8:ℝ)+1/2 < 3/4) (by norm_num)
  refine ⟨V,max 1 q,2*r,min δ (1/8),by linarith,le_max_left _ _,by linarith,
    by positivity,?_⟩
  filter_upwards [hm,h,h₀,reach_scale,eventually_ge_atTop 1]
    with t hm h h₀ ht' ht W hW A p hA hp hf D u hD hu hu'
  have ht₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht
  have hu₀ := zero_lt_one.trans_le hu
  have hp' := hq.trans_le ((le_max_right _ _).trans hp)
  have hA' := zero_lt_one.trans_le hA
  have hD' := zero_lt_one.trans_le hD
  have hb := beta_pos t
  have h₁ := hu'.trans (rpow_le_rpow_of_exponent_le ht₁ (min_le_left _ _))
  have h₂ := hu'.trans (rpow_le_rpow_of_exponent_le ht₁ (min_le_right _ _))
  have h₃ := h₂.trans ((rpow_le_rpow_of_exponent_le ht₁
    (by norm_num : (1/8:ℝ) ≤ 1/2)).trans ht')
  have h₄ : (clocks t).real {ω | ¬Central t (E*(A*u^p)*beta t) ω} ≤ E*exp (-u) := by
    apply le_trans _ ((h u hu h₁).trans (mul_le_mul_of_nonneg_right hE' (exp_pos _).le))
    have h₅ : B*beta t*u^q ≤ E*(A*u^p)*beta t := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hE'
        ((rpow_le_rpow_of_exponent_le hu ((le_max_right _ _).trans hp)).trans
          (le_mul_of_one_le_left (by positivity) hA))
        (by positivity) (zero_le_one.trans hE)) hb.le
    exact measureReal_mono (fun _ hz he => hz (Central.mono he h₅))
  obtain ⟨M,hM⟩ := hm D hD
  have hc := h₀ u hu h₂
  rw [show (6:ℝ)*(2*1+1)=18 by norm_num] at hc
  apply le_trans _ ((M.uniform_tail hW hC hE hA hp' hf hu ht₀ h₃ hc h₄).trans
    ((mesh_cost M hD hE hr hM u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hv' (by positivity)) (exp_pos _).le)))
  exact measureReal_mono (fun _ hz he => hz (EveryPair.mono hW he
    (mul_le_mul_of_nonneg_right hv (by positivity))))

theorem Regime.uniform (R : Regime) (hw : WindowTail) :
    ∃ C p₀ r δ : ℝ, 1 ≤ C ∧ 1 ≤ p₀ ∧ 1 ≤ r ∧ 0 < δ ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ A p : ℝ, 1 ≤ A → p₀ ≤ p → Concentration t A p →
      ∀ D u : ℝ, 1 ≤ D → 1 ≤ u → u ≤ (t:ℝ)^δ →
        (clocks t).real {ω | ¬EveryPair t D (C*(A*u^p)) ω} ≤ C*D^r*exp (-u) := by
  obtain ⟨C,p₀,r,δ,hC,hp,hr,hδ,h⟩ := R.weighted_uniform hw
  refine ⟨C,p₀,r,δ,hC,hp,hr,hδ,?_⟩
  filter_upwards [h] with t he using he _ (unit_admissible t)

end
end KPZ.Centered
