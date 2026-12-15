module

public import KPZ.Comparison.Motion.Localization

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}

theorem small_incline (hq : Cone q) (hp : |p| ≤ incline q)
    (he : continued q b = speed-dual p+p*b) (hb : 2*|b| ≤ q) :
    |p| *|b| ≤ loss (2*|b|) := by
  have hb' : 0 ≤ 2*|b| := by positivity
  have h₀ := hq.nonneg b
  have h₁ := le_abs_self (p*b)
  rw [abs_mul] at h₁
  rcases le_total 0 p with h|h
  · have h₂ := hq.support hp (2*|b|)
    rw [inside (by rwa [abs_of_nonneg hb'])] at h₂
    rw [abs_of_nonneg h] at h₁ ⊢
    linarith only [h₀,h₁,h₂,he]
  have h₂ := hq.support hp (-(2*|b|))
  rw [inside (by rwa [abs_neg,abs_of_nonneg hb']),← loss_abs (-(2*|b|)),abs_neg,
    abs_of_nonneg hb'] at h₂
  rw [abs_of_nonpos h] at h₁ ⊢
  linarith only [h₀,h₁,h₂,he]

theorem loss_factor (hl : SuperlinearLoss) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ b : ℝ, 0 < b → A*b ≤ 1 → 2*A*loss (2*b) ≤ loss (A*b) := by
  obtain ⟨c,η,hc,hη,h⟩ := hl
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (((tendsto_rpow_atTop hη).const_mul_atTop hc).eventually_ge_atTop 4)).exists
  have hr₀ := zero_lt_one.trans_le hr
  refine ⟨2*r,by linarith,?_⟩
  intro b hb h₁
  have h₂ : 2*b ≤ 2*r*b := by linarith only [le_mul_of_one_le_left hb.le hr]
  have h₃ := h (2*b) (2*r*b) (by positivity) h₂ h₁
  rw [show 2*r*b/(2*b) = r by field_simp,rpow_add hr₀,rpow_one] at h₃
  have h₄ := loss_nn (by positivity : 0 ≤ 2*b) (h₂.trans h₁)
  linarith only [h₃,mul_le_mul_of_nonneg_right hr' (mul_nonneg hr₀.le h₄)]

def Separated (q A : ℝ) :=
  ∀ b : ℝ, A*|b| ≤ q → ∃ p : ℝ, |p| ≤ incline q ∧
    continued q b = speed-dual p+p*b ∧
    ∀ z : ℝ, A*|b| ≤ |z| → 2*p*z ≤ continued q z

theorem separate (hl : SuperlinearLoss) (hq : Cone q) : ∃ A : ℝ, 2 ≤ A ∧ Separated q A := by
  obtain ⟨A,hA,h⟩ := loss_factor hl
  have ha : 0 < A := by linarith
  refine ⟨A,hA,?_⟩
  intro b hb
  rcases eq_or_ne b 0 with rfl|hb'
  · refine ⟨0,by simpa using hq.incline_nonneg,by simp [hq.zero,dual_zero],?_⟩
    exact fun z _ => by simpa using hq.nonneg z
  obtain ⟨p,hp,he⟩ := hq.line b
  refine ⟨p,hp,he,?_⟩
  intro z hz
  have h₀ := abs_pos.mpr hb'
  have h₁ := small_incline hq hp he ((mul_le_mul_of_nonneg_right hA h₀.le).trans hb)
  have h₂ := h _ h₀ (hb.trans hq.lt.le)
  have h₃ : 2*|p| ≤ loss (A*|b|)/(A*|b|) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ ha.le]
  have h₄ := hq.linear (mul_pos ha h₀) hb hz
  have h₅ := le_abs_self (p*z)
  rw [abs_mul] at h₅
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_right h₃ (abs_nonneg z)]

end
end KPZ.Comparison.Motion
