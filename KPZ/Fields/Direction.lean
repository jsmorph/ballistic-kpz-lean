module

public import KPZ.Fields.LossGap

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {t : ℝ≥0} {c α E : ℝ} {y : ℤ}

def direction (t : ℝ≥0) (y : ℤ) := |(y : ℝ)| / (maxSpeed*t)

def radius (t : ℝ≥0) (y : ℤ) := |(y : ℝ)| / (maxSpeed*spatialWidth t)

def radialCost (t : ℝ≥0) (y : ℤ) := t * loss (direction t y)

def lowerFactor (c : ℝ) := min (1/2) (4*c/speed)

theorem lowerFactor_pos (hc : 0 < c) : 0 < lowerFactor c :=
  lt_min (by norm_num) (div_pos (by positivity) speed_pos)

theorem direction_nonneg (t : ℝ≥0) (y : ℤ) : 0 ≤ direction t y :=
  div_nonneg (abs_nonneg _) (mul_nonneg maxSpeed_pos.le t.coe_nonneg)

theorem direction_mul (ht : 0 < t) (y : ℤ) :
    direction t y * (maxSpeed*t) = |(y : ℝ)| :=
  div_mul_cancel₀ _ (mul_pos maxSpeed_pos (NNReal.coe_pos.mpr ht)).ne'

theorem radius_mul (ht : 0 < t) (y : ℤ) :
    radius t y * (maxSpeed*spatialWidth t) = |(y : ℝ)| :=
  div_mul_cancel₀ _ (mul_pos maxSpeed_pos (spatialWidth_pos ht)).ne'

theorem radius_eq (t : ℝ≥0) (y : ℤ) : radius t y = direction t y / angularWidth t := by
  rw [radius,direction,spatialWidth,div_div,mul_assoc]

theorem radial_nonneg (hy : direction t y ≤ 1) : 0 ≤ radialCost t y :=
  mul_nonneg t.coe_nonneg (loss_nn (direction_nonneg _ _) hy)

theorem Slab.lower {ω : Slice} (h : Slab t c α E ω) (ht : 0 < t)
    (hc : 0 < c) (hα : α ≤ 1/2) (hE : 0 ≤ E)
    (hy : passageScore 0 y ω ≠ ⊥) :
    direction t y ≤ 1 ∧ lowerFactor c * radialCost t y ≤ Q0 t 0 y ω + E := by
  have hp := NNReal.coe_pos.mpr ht
  have h₀ := direction_nonneg t y
  have h₁ : direction t y ≤ 1 := (div_le_one (mul_pos maxSpeed_pos hp)).mpr (h.1 y hy)
  refine ⟨h₁,?_⟩
  rcases le_or_gt |(y : ℝ)| ((t : ℝ)/4) with hz|hz
  · have hv : direction t y ≤ |(y : ℝ)/t| := by
      rw [direction,abs_div,abs_of_pos hp]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hp (le_mul_of_one_le_left hp.le maxSpeed_one)
    have hv' : |(y : ℝ)/t| ≤ 1 := by rw [abs_div,abs_of_pos hp,div_le_one hp]; linarith
    have h₂ : radialCost t y ≤ shapeCost t 0 y := by
      have he := loss_increase h₀ hv hv'
      rw [loss_abs] at he
      rw [shapeCost,Int.cast_zero,sub_zero]
      exact mul_le_mul_of_nonneg_left he hp.le
    have h₃ := (abs_le.mp (AccuratePair.iff.mp (h.2.2.origin (y := y) (by linarith))).2).1
    have h₄ := radial_nonneg h₁
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_right (show lowerFactor c ≤ 1/2 from min_le_left _ _) h₄,
      mul_le_mul_of_nonneg_right hα (h₄.trans h₂)]
  · have h₂ := (h.2.1 0 y (by rw [Int.cast_zero,abs_zero]; exact (mul_pos maxSpeed_pos hp).le)).2
      (by simpa using hz)
    have h₃ := loss_upper (by rwa [abs_of_nonneg h₀] : |direction t y| ≤ 1)
    have h₄ := (le_div_iff₀ speed_pos).mp (show lowerFactor c ≤ 4*c/speed from min_le_right _ _)
    unfold radialCost
    linarith only [h₂,hE,mul_le_mul_of_nonneg_right h₄ hp.le,
      mul_le_mul_of_nonneg_left h₃ (mul_pos (lowerFactor_pos hc) hp).le]

theorem radial_linear (ht : 0 < t) (hy : direction t y ≤ 1) :
    radius t y ≤ 1 + radialCost t y / beta t := by
  have hv := direction_nonneg t y
  rcases le_or_gt (radius t y) 1 with h|h
  · exact h.trans (le_add_of_nonneg_right (div_nonneg (radial_nonneg hy) (beta_pos t).le))
  apply le_add_of_nonneg_of_le zero_le_one
  rw [le_div_iff₀ (beta_pos t)]
  apply cost_lower ht (by rwa [abs_of_nonneg hv]) h
  rw [abs_of_nonneg hv,radius_eq,spatialWidth,mul_comm (t : ℝ),
    ← mul_assoc,div_mul_cancel₀ _ (angularWidth_pos ht).ne']

theorem SuperlinearLoss.radial (hg : SuperlinearLoss) :
    ∃ a η : ℝ, 0 < a ∧ 0 < η ∧ ∀ {t : ℝ≥0} {y : ℤ} {R : ℝ},
      0 < t → direction t y ≤ 1 → 1 ≤ R → R < radius t y →
        a * R^(1+η) * beta t ≤ radialCost t y := by
  obtain ⟨a,η,ha,hη,h⟩ := hg
  refine ⟨a,η,ha,hη,?_⟩
  intro t y R ht hy hR hr
  rw [radius_eq] at hr
  have hw := angularWidth_pos ht
  have hl := (one_lt_div hw).mp (hR.trans_lt hr)
  have hu : beta t / (t : ℝ) ≤ loss 1 :=
    le_of_not_gt fun h' => (hl.trans_le hy).ne (width_one h'.le)
  have h₁ := h _ _ hw hl.le hy
  have h₂ := rpow_le_rpow (zero_le_one.trans hR) hr.le (by positivity : 0 ≤ 1+η)
  have h₃ := loss_nn hw.le (angularWidth_le_one ht)
  have h₄ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ ha.le) h₃).trans h₁
  rw [← angularWidth_loss ht hu,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₄ t.coe_nonneg

end
end KPZ.Fields
