module

public import KPZ.Comparison.Endpoint.Theorem

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}

structure Cone (q : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1

def incline (q : ℝ) := -slopePlus q

def continued (q z : ℝ) :=
  if |z| ≤ q then loss z else loss q + incline q*(|z|-q)

def bill (q h z : ℝ) := h*continued q (z/h)

theorem Cone.interior (hq : Cone q) : |q| < 1 := by rw [abs_of_pos hq.pos]; exact hq.lt

theorem Cone.contact (hq : Cone q) : dual (incline q) = profile q + incline q*q := by
  rw [incline,support_dual hq.interior ⟨le_rfl,slope_order hq.interior⟩]
  ring

theorem Cone.incline_nonneg (hq : Cone q) : 0 ≤ incline q := by
  apply nonneg_of_mul_nonneg_left _ hq.pos
  linarith only [hq.contact,speed_le_dual (incline q),profile_upper hq.interior.le]

theorem Cone.incline_mono (hx : Cone x) (hq : Cone q) (h : x ≤ q) :
    incline x ≤ incline q := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  linarith only [hx.contact,hq.contact,le_dual (incline x) hq.interior.le,
    le_dual (incline q) hx.interior.le]

theorem dual_abs (p : ℝ) : dual |p| = dual p := by
  rcases le_total 0 p with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,dual_even]

theorem Cone.support (hq : Cone q) (hp : |p| ≤ incline q) (z : ℝ) :
    speed-dual p+p*z ≤ continued q z := by
  unfold continued
  split_ifs with h
  · unfold loss
    linarith only [le_dual p (h.trans hq.lt.le)]
  have hu := le_dual |p| hq.interior.le
  rw [dual_abs] at hu
  have hv := le_abs_self (p*z)
  rw [abs_mul] at hv
  unfold loss
  linarith only [hu,hv,mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (le_of_not_ge h))]

theorem continued_abs (q z : ℝ) : continued q |z| = continued q z := by
  simp only [continued,abs_abs,loss_abs]

theorem Cone.zero (hq : Cone q) : continued q 0 = 0 := by
  simp [continued,hq.pos.le,loss_zero]

theorem Cone.contact_nonneg (hq : Cone q) (hz : 0 ≤ z) :
    ∃ p : ℝ, |p| ≤ incline q ∧ continued q z = speed-dual p+p*z := by
  rcases hz.eq_or_lt with rfl|hz
  · exact ⟨0,by simpa using hq.incline_nonneg,by simp [hq.zero,dual_zero]⟩
  rw [continued,abs_of_pos hz]
  split_ifs with h
  · have he : Cone z := ⟨hz,h.trans_lt hq.lt⟩
    exact ⟨incline z,by rw [abs_of_nonneg he.incline_nonneg]; exact he.incline_mono hq h,
      by rw [he.contact,loss]; ring⟩
  exact ⟨incline q,by rw [abs_of_nonneg hq.incline_nonneg],by rw [hq.contact,loss]; ring⟩

theorem Cone.line (hq : Cone q) (z : ℝ) :
    ∃ p : ℝ, |p| ≤ incline q ∧ continued q z = speed-dual p+p*z := by
  rcases le_total 0 z with h|h
  · exact hq.contact_nonneg h
  obtain ⟨p,hp,he⟩ := hq.contact_nonneg (abs_nonneg z)
  rw [continued_abs,abs_of_nonpos h] at he
  exact ⟨-p,by rwa [abs_neg],by rw [dual_even,he]; ring⟩

theorem Cone.nonneg (hq : Cone q) (z : ℝ) : 0 ≤ continued q z := by
  simpa [dual_zero] using hq.support (p := 0) (by simpa using hq.incline_nonneg) z

theorem Cone.upper (hq : Cone q) (z : ℝ) : continued q z ≤ incline q * |z| := by
  obtain ⟨p,hp,he⟩ := hq.line z
  have hh := le_abs_self (p*z)
  rw [abs_mul] at hh
  linarith only [hh,he,speed_le_dual p,mul_le_mul_of_nonneg_right hp (abs_nonneg z)]

theorem Cone.convex (hq : Cone q) : ConvexOn ℝ Set.univ (continued q) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  simp only [smul_eq_mul]
  obtain ⟨p,hp,hh⟩ := hq.line (a*x+b*y)
  linarith only [hh,mul_le_mul_of_nonneg_left (hq.support hp x) ha,
    mul_le_mul_of_nonneg_left (hq.support hp y) hb,congrArg (· * (speed-dual p)) he]

end
end KPZ.Comparison.Shape
