module

public import KPZ.EnvelopeMotion.Domain
public import KPZ.RealMotion.Slabs
public import KPZ.RealMotion.Fixed

@[expose] public section

namespace KPZ.EnvelopeMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion
open RealMotion Fields.Contact

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {α f Δ K : ℝ} {T L : ℝ≥0}

def weight (α : ℝ) (t : ℝ≥0) (x r : ℝ) := r+log (2+|x|/realSpan α t)

theorem Scales.span_pos (s : Scales α T L) (ht : 1 ≤ t) : 0 < realSpan α t := by
  linarith only [s.short t ht,spatialWidth_pos (zero_lt_one.trans_le ht)]

theorem Scales.weight (s : Scales α T L) (ht : 1 ≤ t) (hr : 1 ≤ r) (x : ℝ) :
    r+log (2+|x|/spatialWidth t) ≤ L*EnvelopeMotion.weight α t x r ∧
    r ≤ EnvelopeMotion.weight α t x r := by
  have hw := s.span_pos ht
  have hv := spatialWidth_pos (zero_lt_one.trans_le ht)
  have hL : 1 ≤ (L:ℝ) := s.one
  have hl := zero_lt_one.trans_le hL
  have hw' := (s.long t ht).trans (s.grow ht).2
  have h₁ : 2+|x|/spatialWidth t ≤ (L:ℝ)*(2+|x|/realSpan α t) := by
    rw [mul_add,← mul_div_assoc]
    apply add_le_add (by linarith only [hL])
    rw [div_le_div_iff₀ hv hw]
    linarith only [mul_le_mul_of_nonneg_left hw' (abs_nonneg x)]
  have h₂ := log_le_log (by positivity) h₁
  rw [log_mul hl.ne' (by positivity)] at h₂
  have h₃ : r ≤ EnvelopeMotion.weight α t x r :=
    le_add_of_nonneg_right (log_two_add (by positivity))
  refine ⟨?_,h₃⟩
  have h₄ := mul_le_mul_of_nonneg_left (hr.trans h₃) (sub_nonneg.mpr hL)
  unfold EnvelopeMotion.weight at h₄ ⊢
  linarith only [h₂,h₄,log_le_sub_one_of_pos hl]

def inflate (L C p : ℝ) := 2*(C*L^p)

theorem inflate_ge (hL : 1 ≤ (L:ℝ)) (hC : 1 ≤ C) (hp : 1 ≤ p) :
    C ≤ inflate L C p ∧ C*L ≤ inflate L C p := by
  have h₁ := zero_le_one.trans hC
  have h₂ : (L:ℝ) ≤ (L:ℝ)^p := by simpa using rpow_le_rpow_of_exponent_le hL hp
  have h₃ := le_mul_of_one_le_right h₁ hL
  have h₄ := mul_le_mul_of_nonneg_left h₂ h₁
  unfold inflate
  constructor <;> linarith

theorem inflate_mono (hL : 1 ≤ (L:ℝ)) (hC : 1 ≤ C) (hp : 1 ≤ p) (hv : 0 ≤ v)
    (hv' : v ≤ L*u) (hx : 0 ≤ x) (hy : x ≤ 2*y) :
    C*v^p*x ≤ inflate L C p*u^p*y := by
  have hl := zero_lt_one.trans_le hL
  have hu := nonneg_of_mul_nonneg_right (hv.trans hv') hl
  have hc := zero_lt_one.trans_le hC
  calc
    _ ≤ C*(L*u)^p*(2*y) := mul_le_mul
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hv hv' (zero_le_one.trans hp)) hc.le)
      hy hx (by positivity)
    _ = _ := by rw [mul_rpow hl.le hu]; unfold inflate; ring

end
end KPZ.EnvelopeMotion
