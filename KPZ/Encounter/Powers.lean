module

public import KPZ.Encounter.Uniform
public import KPZ.Response.AnnulusFeasible

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration
open Response.Coordinates
open Response.Coordinates.Annulus
open Fields Real

variable {C D p σ θ ζ ρ τ b δ : ℝ} {n : ℝ≥0}

theorem absorb {a b : ℝ} (ha : a < b) (hD : 0 < D) (C : ℝ) :
    ∀ᶠ n : ℝ≥0 in atTop, C*(n:ℝ)^a ≤ D*(n:ℝ)^b := by
  filter_upwards [Diameter.power_large (sub_pos.mpr ha) (C/D),eventually_gt_atTop 0]
    with n h hn
  rw [rpow_sub (NNReal.coe_pos.mpr hn),div_le_div_iff₀ hD (by positivity)] at h
  exact h.trans_eq (mul_comm _ _)

private theorem ratio_upper {s t : ℝ≥0} (hs : 0 < s) (ht : s ≤ t) :
    spatialWidth t ≤ (t:ℝ)/s*spatialWidth s := by
  have h := (spatialWidth_ratio hs ht).1
  rw [div_le_div_iff₀ (NNReal.coe_pos.mpr (hs.trans_le ht))
    (spatialWidth_pos (hs.trans_le ht))] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (NNReal.coe_pos.mpr hs)]
  linarith only [h]

theorem first_width (hC : 0 < C) (hσ : 0 < σ)
    (hζ : 0 < ζ) (hζ' : ζ < ρ) (hρ' : 2*ρ ≤ σ) (hτ : 0 < τ) :
    ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, n ≤ N → (N:ℝ) = (n:ℝ)^(1+ζ) →
      C*(N:ℝ)^(-σ)*spatialWidth N ≤ τ*spatialWidth (n^(1-ρ/2)) := by
  have ha : -σ+(1+ζ-(1-ρ/2)) < 0 := by linarith
  filter_upwards [absorb ha hτ C,eventually_ge_atTop 1] with n h hn N ht he
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ := zero_lt_one.trans_le hn'
  have hr : n^(1-ρ/2) ≤ n := NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_rpow]
    exact (rpow_le_rpow_of_exponent_le hn' (by linarith : 1-ρ/2 ≤ 1)).trans_eq (rpow_one _))
  have hp : 0 < n^(1-ρ/2) := by have hn₀ := zero_lt_one.trans_le hn; positivity
  have hw := ratio_upper hp (hr.trans ht)
  apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C*(N:ℝ)^(-σ))).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (spatialWidth_pos hp).le
  have ht' := rpow_le_rpow_of_nonpos h₀ (NNReal.coe_le_coe.mpr ht) (neg_nonpos.mpr hσ.le)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' hC.le) (by positivity)).trans
  rw [he,NNReal.coe_rpow,← rpow_sub h₀,mul_assoc,← rpow_add h₀]
  simpa using h

theorem second_width (hD : 1 ≤ D) (hp : 1 ≤ p) (hθ : 0 < θ) (hθ' : θ ≤ 1/4)
    (hρ : ρ < θ) (hτ : 0 < τ) :
    ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, (N:ℝ) ≤ (n:ℝ)^2 →
      0 ≤ amplitude n N D p ∧
      4*amplitude n N D p*spatialWidth (n^(1-θ)) ≤ τ*spatialWidth (n^(1-ρ/2)) := by
  obtain ⟨c,u,hc,hu,h⟩ := beta_growth
  let d := (1-ρ/2-(1-θ))*u
  have hd : 0 < d := mul_pos (by linarith) hu
  filter_upwards [amplitude_small hD hp (half_pos hd),
    absorb (half_lt_self hd) (mul_pos hτ hc) 1,eventually_ge_atTop 1]
    with n hA hB hn N hN
  obtain ⟨h₁,h₂⟩ := hA N hN
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ := zero_lt_one.trans_le hn'
  have hM : 1 ≤ n^(1-θ) := NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_one,NNReal.coe_rpow]
    exact one_le_rpow hn' (by linarith))
  have hM₀ := zero_lt_one.trans_le hM
  have hMr : n^(1-θ) ≤ n^(1-ρ/2) := NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_rpow,NNReal.coe_rpow]
    exact rpow_le_rpow_of_exponent_le hn' (by linarith))
  have h₃ := h _ _ hM hMr
  rw [NNReal.coe_rpow,NNReal.coe_rpow,← rpow_sub h₀,← rpow_mul h₀.le,
    le_div_iff₀ (beta_pos _)] at h₃
  have h₄ := (spatialWidth_ratio hM₀ hMr).2
  rw [div_le_div_iff₀ (spatialWidth_pos (hM₀.trans_le hMr)) (beta_pos _)] at h₄
  have h₅ : c*(n:ℝ)^d*spatialWidth (n^(1-θ)) ≤ spatialWidth (n^(1-ρ/2)) := by
    apply le_of_mul_le_mul_left _ (beta_pos (n^(1-θ)))
    unfold d
    linarith only [h₄,mul_le_mul_of_nonneg_right h₃ (spatialWidth_pos hM₀).le]
  refine ⟨zero_le_one.trans h₁,?_⟩
  have h₆ : 4*amplitude n N D p ≤ τ*(c*(n:ℝ)^d) := by
    linarith only [hB,h₁,h₂]
  apply (mul_le_mul_of_nonneg_right h₆ (spatialWidth_pos hM₀).le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₅ hτ.le


theorem mesh_error (hC : 0 < C) (hθ : 0 < θ) (hθ' : θ ≤ 1/4)
    (hζ : ζ < θ) (hσ : 4*θ ≤ σ) :
    ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, n ≤ N → (N:ℝ) = (n:ℝ)^(1+ζ) →
      2*((N:ℝ)/↑(n^(1-θ)))*(C*(N:ℝ)^(-σ)) + failure n ≤ (n:ℝ)^(-θ) := by
  have ha : (1+ζ-(1-θ))+ -σ < -θ := by linarith
  have hb : (-64:ℝ) < -θ := by linarith
  filter_upwards [absorb ha (by norm_num : (0:ℝ) < 1/2) (2*C),
    absorb hb (by norm_num : (0:ℝ) < 1/2) 1,eventually_gt_atTop 0] with n h₁ h₂ hn N ht he
  have h₀ := NNReal.coe_pos.mpr hn
  have ht' := rpow_le_rpow_of_nonpos h₀ (NNReal.coe_le_coe.mpr ht)
    (show -σ ≤ 0 by linarith)
  have he' : failure n = 1*(n:ℝ)^(-64:ℝ) := by
    unfold Annulus.failure Annulus.small
    rw [inv_pow,inv_pow,← pow_mul,← pow_mul,rpow_neg h₀.le,
      one_mul,show (64:ℝ) = ((16*2*2:ℕ):ℝ) by norm_num,rpow_natCast]
  rw [he']
  apply le_trans _ (show 1/2*(n:ℝ)^(-θ)+1/2*(n:ℝ)^(-θ) ≤ (n:ℝ)^(-θ) by linarith)
  refine add_le_add ?_ h₂
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' hC.le) (by positivity)).trans
  rw [he,NNReal.coe_rpow,← rpow_sub h₀]
  rw [rpow_add h₀] at h₁
  linarith only [h₁]

theorem mesh_times (hθ' : θ ≤ 1/4) (hδ : 3*θ ≤ δ)
    (hρ' : ρ < θ) (hζ : 0 < ζ) (hζ' : ζ < ρ) :
    ∀ᶠ n : ℝ≥0 in atTop,
      let N := n^(1+ζ)
      let M := n^(1-θ)
      n ≤ N ∧ (N:ℝ) ≤ (n:ℝ)^2 ∧ 1 ≤ M ∧ N^(1-δ) ≤ M ∧
        2*(M:ℝ) ≤ N ∧ 3*(M:ℝ) ≤ (n:ℝ)^(1-ρ/8) := by
  filter_upwards [absorb (show 1-θ < 1-ρ/8 by linarith) one_pos 3,
    eventually_ge_atTop 1] with n h hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ := zero_lt_one.trans_le hn'
  simp only [← NNReal.coe_le_coe,NNReal.coe_rpow,NNReal.coe_one,← rpow_mul h₀.le]
  have hN : (n:ℝ) ≤ (n:ℝ)^(1+ζ) :=
    (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hn' (by linarith))
  have hM := one_le_rpow hn' (by linarith : 0 ≤ 1-θ)
  rw [one_mul] at h
  refine ⟨hN,?_,hM,?_,?_,h⟩
  · rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_le hn' (by linarith)
  · apply rpow_le_rpow_of_exponent_le hn'
    nlinarith only [hδ,hζ,hζ',hρ']
  · linarith only [hM,h,rpow_le_rpow_of_exponent_le hn'
      (by linarith : 1-ρ/8 ≤ 1+ζ)]

theorem mesh_slack (hθ : θ ≤ 1/4) (hζ : 0 < ζ) (hb : 0 < b) :
    ∀ᶠ n : ℝ≥0 in atTop,
      let A := 8*(log (n:ℝ))^b
      2*A+1 ≤ beta ((n^(1+ζ))^(1-(1/4:ℝ))) ∧ A ≤ beta (n^(1-θ)) := by
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [polylog_slack (by norm_num : (0:ℝ) < 1/2) (b+1),
    ht.eventually_ge_atTop 1,(tendsto_log_atTop.comp ht).eventually_ge_atTop 17]
    with n h hn hl
  change 1 ≤ (n:ℝ) at hn
  change 17 ≤ log (n:ℝ) at hl
  have h₀ : 1 ≤ log (n:ℝ) := by linarith
  have h₁ := one_le_rpow h₀ hb.le
  have h₂ : 2*(8*(log (n:ℝ))^b)+1 ≤ (log (n:ℝ))^(b+1) := by
    rw [rpow_add (zero_lt_one.trans_le h₀),rpow_one]
    linarith only [h₁,mul_le_mul_of_nonneg_left hl (zero_le_one.trans h₁)]
  have h₃ (t : ℝ≥0) (he : (n:ℝ)^(1/2:ℝ) ≤ t) :=
    h t (NNReal.coe_le_coe.mp ((one_le_rpow hn (by norm_num)).trans he)) he
  refine ⟨h₂.trans (h₃ _ ?_),(le_trans (by linarith only [h₁]) h₂).trans (h₃ _ ?_)⟩
  all_goals
    simp only [NNReal.coe_rpow,← rpow_mul n.coe_nonneg]
    exact rpow_le_rpow_of_exponent_le hn (by linarith)

end
end KPZ.Encounter
