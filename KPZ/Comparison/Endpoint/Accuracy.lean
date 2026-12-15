module

public import KPZ.Comparison.Endpoint.Raw

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}

def Precise (b : Bool) (t : ℝ≥0) (α E : ℝ) (ω : Slice) :=
  ∀ x y : ℤ, |(x : ℝ)| ≤ t → |(y : ℝ)| ≤ t → |(y : ℝ)-x| ≤ t/2 →
    reaches b ω x y ∧
      |cost b t ω x y - shapeCost t x y| ≤ α*shapeCost t x y + α*shapeCost t 0 x + E

theorem Precise.origin (h : Precise b t α E ω) (hy : |(y : ℝ)| ≤ t/2) :
    reaches b ω 0 y ∧ |cost b t ω 0 y - shapeCost t 0 y| ≤ α*shapeCost t 0 y + E := by
  have hh := h 0 y (by simp) (by linarith [t.coe_nonneg]) (by simpa using hy)
  simpa [shapeCost,loss_zero] using hh

def Doubling (D : ℝ) := ∀ z : ℝ, 0 < z → z ≤ 1/2 → loss (2*z) ≤ D * loss z

theorem Doubling.triangle (hd : Doubling D) (hD : 0 < D) (ht : 0 < t)
    (hx : |(x : ℝ)| ≤ t) (hy : |(y : ℝ)| ≤ t) (hxy : |(y : ℝ)-x| ≤ t/2) :
    shapeCost t 0 y ≤ D*(shapeCost t 0 x + shapeCost t x y) := by
  have hp := NNReal.coe_pos.mpr ht
  have hu := shape_nn (x := 0) (y := x) ht (by simpa)
  have hv := shape_nn (x := x) (y := y) ht (by linarith)
  rcases eq_or_ne y 0 with rfl|h
  · simp only [shapeCost,sub_self,zero_div,loss_zero,mul_zero] at *
    exact mul_nonneg hD.le (add_nonneg hu hv)
  let r := |(y : ℝ)|/t/2
  have hr : 0 < r := by
    have : (y:ℝ) ≠ 0 := by exact_mod_cast h
    unfold r
    positivity
  have hr' : r ≤ 1/2 := by
    exact div_le_div_of_nonneg_right ((div_le_one hp).mpr hy) zero_le_two
  have h₀ : shapeCost t 0 y ≤ D*(t*loss r) := by
    have he := hd r hr hr'
    rw [show 2*r = |(y:ℝ)|/t by unfold r; ring] at he
    rw [shapeCost,Int.cast_zero,sub_zero,← loss_abs,abs_div,abs_of_pos hp,mul_left_comm D]
    exact mul_le_mul_of_nonneg_left he hp.le
  refine h₀.trans (mul_le_mul_of_nonneg_left ?_ hD.le)
  rcases le_or_gt r (|(x : ℝ)|/t) with h|h
  · apply le_add_of_le_of_nonneg _ hv
    rw [shapeCost,Int.cast_zero,sub_zero,← loss_abs ((x:ℝ)/t),abs_div,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (loss_increase hr.le h ((div_le_one hp).mpr hx)) hp.le
  · have h' : r ≤ |(y:ℝ)-x|/t := by
      have he := div_le_div_of_nonneg_right (abs_sub_abs_le_abs_sub (y:ℝ) x) hp.le
      rw [sub_div] at he
      unfold r at *
      linarith only [h,he]
    apply le_add_of_nonneg_of_le hu
    rw [shapeCost,← loss_abs (((y:ℝ)-x)/t),abs_div,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (loss_increase hr.le h'
      ((div_le_one hp).mpr (by linarith))) hp.le

theorem precise (h : CostControl t a E ω) (hd : Doubling D) (hD : 0 < D)
    (ht : 0 < t) (ha : 0 < a) (hα : a*(1+D) ≤ α) (b : Bool) :
    Precise b t α E ω := by
  intro x y hx hy hxy
  have h₀ := shape_nn (x := 0) (y := x) ht (by simpa)
  have h₁ := shape_nn (x := x) (y := y) ht (by linarith [t.coe_nonneg])
  have h₂ : a ≤ α := by nlinarith
  cases b
  · obtain ⟨hl,hb⟩ := AccuratePair.iff.mp (h x y hx hxy)
    exact ⟨hl,hb.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₂ h₁)
      (mul_le_mul_of_nonneg_right h₂ h₀)) le_rfl)⟩
  · obtain ⟨hl,hb⟩ := AccuratePair.iff.mp (h y x hy (by rwa [abs_sub_comm]))
    refine ⟨hl,?_⟩
    rw [shape_symm t y x] at hb
    change |Q0 t y x ω - _| ≤ _
    linarith only [hb,mul_le_mul_of_nonneg_left (hd.triangle hD ht hx hy hxy) ha.le,
      mul_le_mul_of_nonneg_right hα h₁,mul_le_mul_of_nonneg_right hα h₀,mul_nonneg ha.le h₀]

end
end KPZ.Comparison.Endpoint
