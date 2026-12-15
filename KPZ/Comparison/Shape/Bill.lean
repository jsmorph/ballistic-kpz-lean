module

public import KPZ.Comparison.Shape.Tangent

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {s u : ℝ}

theorem inside (hz : |z| ≤ q) : continued q z = loss z := by simp [continued,hz]

theorem Cone.ratio (hq : Cone q) (hx : 0 < x) (h : x ≤ y) :
    continued q x / x ≤ continued q y / y := by
  simpa only [hq.zero,sub_zero] using hq.convex.secant_mono (a := 0)
    (Set.mem_univ _) (Set.mem_univ x) (Set.mem_univ y) hx.ne' (hx.trans_le h).ne' h

theorem Cone.linear (hq : Cone q) (hx : 0 < x) (hx' : x ≤ q) (hz : x ≤ |z|) :
    loss x/x * |z| ≤ continued q z := by
  have he := hq.ratio hx hz
  rw [inside (by rwa [abs_of_pos hx] : |x| ≤ q),continued_abs] at he
  exact (le_div_iff₀ (hx.trans_le hz)).mp he

theorem Cone.monotone (hq : Cone q) (h : |x| ≤ |y|) : continued q x ≤ continued q y := by
  rcases eq_or_ne x 0 with rfl|hx
  · rw [hq.zero]; exact hq.nonneg _
  have hp := abs_pos.mpr hx
  have h₁ := (div_le_div_iff₀ hp (hp.trans_le h)).mp (hq.ratio hp h)
  rw [continued_abs,continued_abs] at h₁
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,mul_le_mul_of_nonneg_left h (hq.nonneg x)]

theorem bill_inside (hz : |z/s| ≤ q) : bill q s z = s*loss (z/s) := by
  rw [bill,inside hz]

theorem bill_abs (q s z : ℝ) : bill q s |z| = bill q s z := by
  rw [bill,bill,← continued_abs q (|z|/s),← continued_abs q (z/s),abs_div,abs_div,abs_abs]

theorem Cone.bill_zero (hq : Cone q) (s : ℝ) : bill q s 0 = 0 := by
  rw [bill,zero_div,hq.zero,mul_zero]

theorem Cone.bill_nonneg (hq : Cone q) (hs : 0 ≤ s) (z : ℝ) : 0 ≤ bill q s z :=
  mul_nonneg hs (hq.nonneg _)

theorem Cone.bill_line (hq : Cone q) (hs : 0 < s) (z : ℝ) :
    ∃ p : ℝ, |p| ≤ incline q ∧ bill q s z = (speed-dual p)*s+p*z := by
  obtain ⟨p,hp,he⟩ := hq.line (z/s)
  refine ⟨p,hp,?_⟩
  rw [bill,he,mul_add,mul_left_comm s p,mul_div_cancel₀ _ hs.ne',mul_comm s]

theorem Cone.bill_support (hq : Cone q) (hp : |p| ≤ incline q) (hs : 0 < s) (z : ℝ) :
    (speed-dual p)*s+p*z ≤ bill q s z := by
  have he := mul_le_mul_of_nonneg_left (hq.support hp (z/s)) hs.le
  rwa [mul_add,mul_left_comm s p,mul_div_cancel₀ _ hs.ne',mul_comm s] at he

theorem Cone.bill_upper (hq : Cone q) (hs : 0 < s) (z : ℝ) :
    bill q s z ≤ incline q * |z| := by
  obtain ⟨p,hp,he⟩ := hq.bill_line hs z
  have h₁ := le_abs_self (p*z)
  rw [abs_mul] at h₁
  linarith only [he,h₁,mul_le_mul_of_nonneg_right hp (abs_nonneg z),
    mul_le_mul_of_nonneg_right (speed_le_dual p) hs.le]

theorem Cone.bill_mono (hq : Cone q) (hs : 0 ≤ s) (h : |x| ≤ |y|) :
    bill q s x ≤ bill q s y := by
  unfold bill
  apply mul_le_mul_of_nonneg_left (hq.monotone _) hs
  rw [abs_div,abs_div]
  exact div_le_div_of_nonneg_right h (abs_nonneg s)

theorem Cone.bill_decreasing (hq : Cone q) (hs : 0 < s) (h : s ≤ u) (z : ℝ) :
    bill q u z ≤ bill q s z := by
  obtain ⟨p,hp,he⟩ := hq.bill_line (hs.trans_le h) z
  linarith only [he,hq.bill_support hp hs z,
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (speed_le_dual p)) (sub_nonneg.mpr h)]

theorem Cone.subadd (hq : Cone q) (hs : 0 < s) (hu : 0 < u) (x y : ℝ) :
    bill q (s+u) (x+y) ≤ bill q s x + bill q u y := by
  obtain ⟨p,hp,he⟩ := hq.bill_line (add_pos hs hu) (x+y)
  linarith only [he,hq.bill_support hp hs x,hq.bill_support hp hu y]

theorem Cone.bill_lower (hq : Cone q) (hs : 0 < s) (hv : 0 < v) (hv' : v ≤ q)
    (hz : v*s ≤ |z|) : loss v/v * |z| ≤ bill q s z := by
  have he := hq.linear hv hv' (z := z/s) (by rwa [abs_div,abs_of_pos hs,le_div_iff₀ hs])
  have h := mul_le_mul_of_nonneg_left he hs.le
  rwa [abs_div,abs_of_pos hs,mul_left_comm s (loss v/v),mul_div_cancel₀ _ hs.ne'] at h

end
end KPZ.Comparison.Shape
