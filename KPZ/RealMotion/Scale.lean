module

public import KPZ.RealMotion.Motion

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

/-- Coordinates relative to the spatial site b and time s. -/
def center (b : ℤ) (s : ℝ) := spaceMap (Equiv.addRight b) ∘ timeShift s

theorem center_law (b : ℤ) (s : ℝ) : MeasurePreserving (center b s) process process :=
  (spaceMap_law _).comp (timeShift_law _)

theorem centered_exact (b : ℤ) (s : ℝ) (ha : -(n:ℝ) ≤ a) (had : a ≤ d) :
    ∀ᵐ ρ ∂process, slab n (center b s ρ) (a,d) =
      relabel (Equiv.addRight b) (ρ (a+s,d+s)) :=
  (center_law b s).quasiMeasurePreserving.ae (slab_exact ha had)

theorem bracket_scale (hA : 1 ≤ A) (ht : (t:ℝ) ≤ A*n) (h : ℝ≥0) (hr : 1 ≤ r) :
    bracket t h r ≤ A*bracket n h r := by
  have hA' := zero_lt_one.trans_le hA
  have h₀ : 2+(t:ℝ)/h ≤ A*(2+(n:ℝ)/h) := by
    rw [mul_add,← mul_div_assoc]
    exact add_le_add (by linarith) (div_le_div_of_nonneg_right ht h.coe_nonneg)
  have h₁ := log_le_log (by positivity) h₀
  rw [log_mul hA'.ne' (by positivity)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (hr.trans (bracket_ge n h r)) (sub_nonneg.mpr hA)
  unfold bracket at h₂ ⊢
  linarith only [h₂,h₁,log_le_sub_one_of_pos hA']

theorem weight_scale (hA : 1 ≤ A) (hn : 0 < n) (hn' : n ≤ t) (ht : (t:ℝ) ≤ A*n)
    (h : ℝ≥0) (x : ℝ) (hr : 1 ≤ r) :
    Comparison.Shape.weight t h x r ≤ A*Comparison.Shape.weight n h x r := by
  have hw := spatialWidth_pos hn
  have hw' := spatialWidth_pos (hn.trans_le hn')
  have h₁ := log_le_log (by positivity : 0 < 2+|x|/spatialWidth t)
    (add_le_add_right (div_le_div_of_nonneg_left (abs_nonneg x) hw (spatialWidth_mono hn hn')) 2)
  have h₂ := le_mul_of_one_le_left
    (log_two_add (by positivity : 0 ≤ |x|/spatialWidth n)) hA
  unfold Comparison.Shape.weight
  rw [mul_add]
  exact add_le_add (bracket_scale hA ht h hr) (h₁.trans h₂)

theorem fee_scale (hA : 1 ≤ A) (ht : (t:ℝ) ≤ A*n) (h : ℝ≥0) (hr : 1 ≤ r)
    (hC : 1 ≤ C) (hD : (C+1)*A^C ≤ D) :
    (C+1)*bracket t h r^C ≤ D*bracket n h r^D := by
  have hD' : C+1 ≤ D := (le_mul_of_one_le_right (by linarith : 0 ≤ C+1)
    (one_le_rpow hA (zero_le_one.trans hC))).trans hD
  have hb := hr.trans (bracket_ge n h r)
  calc
    _ ≤ (C+1)*(A*bracket n h r)^C :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow
        (zero_le_one.trans (hr.trans (bracket_ge _ _ _))) (bracket_scale hA ht h hr)
        (zero_le_one.trans hC)) (by linarith)
    _ ≤ _ := by
      rw [mul_rpow (zero_le_one.trans hA) (zero_le_one.trans hb),← mul_assoc]
      exact power_mono hb (by positivity) hD (by linarith)

end
end KPZ.RealMotion
