module

public import KPZ.RoadLower.Group
public import KPZ.Fields.RoadBand

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open Penalty Road Separation
open scoped Witness Classical

variable {a : PriceScales} {Λ n i j k m t J : ℕ} {w X : ℕ → ℝ} {N : ℕ → ℕ}
  {α u D c K δ b q A H S P : ℝ}

theorem width_rate (hw : Widths Λ a.f w) (hik : i ≤ k) :
    a.rate k*w (i+1) ≤ a.rate i*w (k+1) := by
  have h₁ := deficit_secant hw.penalty (hw.pos (k+1))
    (hw.anti (Nat.add_le_add_right hik 1)) (hw.le_one _)
  rw [hw.value,hw.value,div_le_div_iff₀ (hw.pos _) (hw.pos _)] at h₁
  rw [PriceScales.rate,PriceScales.rate,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ a.ratio_pos.le

theorem later_scale (hw : Widths Λ a.f w) (h : Eligible a Λ w k n u)
    (hik : index a α i ≤ k) (hi : discount a*angle α i ≤ w (index a α i+1)) :
    discount a/2 * angle α i * a.rate k ≤ Contact.price α i * u := by
  obtain ⟨hu,_⟩ := h.band.fits hw a.spacing
  have h₁ := mul_le_mul_of_nonneg_right (index_upper a α i) (hw.pos (k+1)).le
  have h₂ := mul_le_mul_of_nonneg_left hi (a.rate_pos k).le
  linarith only [h₁,h₂,width_rate hw hik,mul_le_mul_of_nonneg_left hu (price_pos α i).le,
    mul_pos (price_pos α i) (hw.pos (k+1))]

theorem coarse_rate (hw : Widths Λ a.f w) (h : Eligible a Λ w k n u) :
    a.rate k ≤ 4*a.ratio*(speed+1)*u := by
  have hu := (h.band.fits hw a.spacing).1
  have h₁ := hw.lower (k+1)
  have hv := speed_pos
  rw [div_le_iff₀ (by positivity)] at h₁
  rw [PriceScales.rate]
  have h₂ : level a.f (k+1) ≤ 4*(speed+1)*u := by
    linarith only [h₁,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ speed+1),
      level_pos a.factor (k+1)]
  linarith only [mul_le_mul_of_nonneg_left h₂ a.ratio_pos.le]

theorem coarse_floor (a : PriceScales) (hα : α ≤ 1/2) :
    ∀ᶠ i : ℕ in atTop, ∀ w N X, LeastPrices a (penalty i) w N X →
      ∀ k ≤ index a α (i+i), 1 ≤ ((2:ℝ)^i)^3*a.rate k ∧ 1 ≤ ((2:ℝ)^i)^4*X k := by
  have hs := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  filter_upwards [hs.eventually_ge_atTop (1/a.f),
    hs.eventually_ge_atTop (4*a.ratio*(speed+1)),price_mesh a hα] with i hi hL hm w N X h k hk
  have h₁ := ((hm w h.toWidths (i+i) (by omega) le_rfl).1).trans (rate_anti a hk)
  have h₂ : 1 ≤ ((2:ℝ)^i)^3*a.rate k := by
    have hf := a.factor
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ((2:ℝ)^i)^3))
    rw [one_div,inv_pow,show (4:ℝ) = 2*2 by norm_num,mul_pow]
    field_simp
    linarith only [(div_le_iff₀ hf).mp hi]
  have h₃ := (coarse_rate h.toWidths (h.valid k)).trans
    (mul_le_mul_of_nonneg_right hL (h.valid k).admissible.positive.le)
  refine ⟨h₂,h₂.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ ((2:ℝ)^i)^3)]

theorem price_drop (hα : 0 ≤ α) (i t : ℕ) :
    (1/(2:ℝ)^t)*Contact.price α i ≤ Contact.price α (i+t) := by
  rw [Contact.price,Contact.price,pow_add]
  have hm := amplitude_mono hα (Nat.le_add_right i t)
  field_simp
  exact hm

theorem late_index (hα : 0 ≤ α) (hw : Widths (penalty i) a.f w)
    (hk : index a α i + J ≤ k) (hs : a.f^J ≤ 1/(2:ℝ)^t)
    (hw' : w (index a α (i+t)+1) ≤ angle α (i+t)) :
    a.rate k ≤ a.f^J*Contact.price α i ∧ a.rate k ≤ Contact.price α (i+t) ∧
    w (k+1) ≤ angle α (i+t) := by
  have h := rate_anti a hk
  rw [rate_shift] at h
  have h₁ := h.trans (mul_le_mul_of_nonneg_left (index_upper _ _ _) (pow_nonneg a.factor.le J))
  have h₂ := h₁.trans ((mul_le_mul_of_nonneg_right hs (price_pos α i).le).trans (price_drop hα i t))
  exact ⟨h₁,h₂,(hw.anti (Nat.add_le_add_right (index_le h₂) 1)).trans hw'⟩

end
end KPZ.RoadLower
