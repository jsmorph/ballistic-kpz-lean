module

public import KPZ.Response.ScaleGain
public import KPZ.Range.Theorem

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

open Calibration Fields

variable {s t : ℝ≥0} {c γ η D : ℝ} {k : ℕ}

private theorem transfer_width (hη : 0 < η) (hc : 0 < c)
    (hs : 0 < s) (hst : s ≤ t)
    (hβ : beta s / (s:ℝ) ≤ loss 1)
    (hg : ((t:ℝ)/s)^γ * spatialWidth t ≤ 4*((t:ℝ)/s)*spatialWidth s)
    (hl : c * (angularWidth s / angularWidth t)^(1+η) * loss (angularWidth t) ≤
      loss (angularWidth s)) :
    c / 4^η * ((t:ℝ)/s)^(γ*η) * beta t * spatialWidth s ≤ spatialWidth t * beta s := by
  have ht := hs.trans_le hst
  have hs' := NNReal.coe_pos.mpr hs
  have ht' := NNReal.coe_pos.mpr ht
  have hv := angularWidth_pos ht
  have hu := angularWidth_pos hs
  have hvu := div_pos hu hv
  have h₁ : ((t:ℝ)/s)^γ / 4 ≤ angularWidth s / angularWidth t := by
    unfold spatialWidth at hg
    rw [← mul_assoc (4*((t:ℝ)/s)),mul_assoc (4:ℝ) _ (s:ℝ),div_mul_cancel₀ _ hs'.ne'] at hg
    rw [div_le_div_iff₀ (by norm_num) hv]
    apply le_of_mul_le_mul_left _ ht'
    linarith only [hg]
  have h₂ : c*(angularWidth s/angularWidth t)^η*loss (angularWidth t)*angularWidth s ≤
      angularWidth t*loss (angularWidth s) := by
    rw [rpow_add hvu,rpow_one] at hl
    field_simp at hl
    linarith only [hl]
  have h₃ := angularWidth_loss hs hβ
  have h₄ := angularWidth_loss ht ((beta_div_antitone hs hst).trans hβ)
  have hw := spatialWidth_pos hs
  have hb := beta_pos t
  rw [rpow_mul (by positivity),
    show c / 4^η * (((t:ℝ)/s)^γ)^η = c*(((t:ℝ)/s)^γ/4)^η by
      rw [div_rpow (by positivity : 0 ≤ ((t:ℝ)/s)^γ) (by norm_num : (0:ℝ) ≤ 4)]; ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h₁ hη.le) hc.le)
    hb.le) hw.le).trans ?_
  rw [← h₃,← h₄,spatialWidth,spatialWidth]
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (t:ℝ)*s by positivity)]

/-- The width-to-amplitude ratio has a positive lower growth exponent. -/
theorem width_growth :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ t : ℝ≥0, s ≤ t →
      c*((t:ℝ)/s)^η*beta t*spatialWidth s ≤ spatialWidth t*beta s := by
  obtain ⟨γ,hγ,_,hg⟩ := Diameter.scale_gain angular_contraction
  obtain ⟨c,η,hc,hη,hl⟩ := superlinear_loss
  have h₀ : 0 < loss 1 := loss_pos one_ne_zero (by norm_num)
  refine ⟨c/4^η,γ*η,by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,beta_div_tendsto.eventually_lt_const h₀,hg]
    with s hs hβ hw t hst
  exact transfer_width hη hc hs hst hβ.le (hw t hst).1
    (hl _ _ (angularWidth_pos (hs.trans_le hst)) (angularWidth_antitone hs hst)
      (angularWidth_le_one hs))

private theorem choose_width (hD : 1 ≤ D) (P : ℝ≥0 → Prop) (hp : ∀ᶠ s in atTop, P s) :
    ∀ᶠ t : ℝ≥0 in atTop, ∃ s : ℝ≥0, P s ∧ 1 ≤ s ∧ s ≤ t ∧
      spatialWidth t = D * spatialWidth s ∧ D*s ≤ t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and hp)
  have ht := (hT T le_rfl).1
  have ht' := zero_lt_one.trans_le ht
  have hd := zero_lt_one.trans_le hD
  filter_upwards [eventually_ge_atTop T,(spatialWidth_tendsto beta_growth).eventually_ge_atTop
    (D * spatialWidth T)] with t h h₁
  have he : spatialWidth t / D ∈ Set.Icc (spatialWidth T) (spatialWidth t) :=
    ⟨(le_div_iff₀' hd).mpr h₁,div_le_self (spatialWidth_pos (ht'.trans_le h)).le hD⟩
  have hc : ContinuousOn spatialWidth (Set.Icc T t) :=
    fun _ hs => (spatialWidth_continuous (ht'.trans_le hs.1)).continuousWithinAt
  obtain ⟨s,⟨hs,hst⟩,hw⟩ := intermediate_value_Icc h hc he
  obtain ⟨hs₁,hp'⟩ := hT s hs
  have hs' := zero_lt_one.trans_le hs₁
  have hw' := spatialWidth_pos hs'
  have hh := (eq_div_iff_mul_eq hd.ne').mp hw
  refine ⟨s,hp',hs₁,hst,hh.symm.trans (mul_comm _ _),?_⟩
  have hf := (div_le_div_iff₀ (NNReal.coe_pos.mpr (hs'.trans_le hst))
    (spatialWidth_pos (hs'.trans_le hst))).mp (spatialWidth_ratio hs' hst).1
  apply le_of_mul_le_mul_left _ hw'
  rw [← hh] at hf
  linarith only [hf]

theorem choose_panel (hD : 2 ≤ D) :
    ∃ W δ : ℝ, 0 < W ∧ 0 < δ ∧ ∀ k : ℕ, 1 ≤ k → ∀ P : ℝ≥0 → Prop,
      (∀ᶠ s in atTop, P s) → ∀ᶠ t : ℝ≥0 in atTop, ∃ s : ℝ≥0,
        P s ∧ 1 ≤ s ∧ s ≤ t ∧ spatialWidth t = D*k*spatialWidth s ∧
        2*k*(s:ℝ) ≤ t ∧ W*(k:ℝ)^δ*beta t ≤ k*beta s := by
  obtain ⟨c,η,hc,hη,hg⟩ := width_growth
  have hd : 0 < D := by linarith
  refine ⟨c/D,η,by positivity,hη,?_⟩
  intro k hk P hp
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ D) hk'
  filter_upwards [choose_width hu _ (hp.and hg)] with t ht
  obtain ⟨s,⟨h₁,h₂⟩,hs,hst,hw,he⟩ := ht
  have hs' := zero_lt_one.trans_le hs
  have hf : 2*k*(s:ℝ) ≤ t := le_trans (by gcongr) he
  refine ⟨s,h₁,hs,hst,hw,hf,?_⟩
  have h₃ : (k:ℝ) ≤ (t:ℝ)/s := (le_div_iff₀ (NNReal.coe_pos.mpr hs')).mpr
    (by linarith only [hf,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) s.coe_nonneg])
  have h₄ := rpow_le_rpow (by positivity) h₃ hη.le
  have h₅ := spatialWidth_pos hs'
  have h₆ := beta_pos t
  have h₇ := h₂ t hst
  rw [hw] at h₇
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ h₅
  linarith only [h₇,mul_le_mul_of_nonneg_right h₄
    (show 0 ≤ c*beta t*spatialWidth s by positivity)]

end Band

end Coordinates

end Response

end
end KPZ
