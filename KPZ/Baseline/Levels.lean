module

public import KPZ.Baseline.Anchor

@[expose] public section

namespace KPZ.Baseline

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Fields Comparison.Shape Comparison.Endpoint Comparison.Motion Avoidance HeightMoments

variable {t r s : ℝ≥0} {x : ℤ} {k : ℕ} {h u a C : ℝ}

def residual (u : ℝ) := exp (-u/24)

theorem residual_pos (u : ℝ) : 0 < residual u := exp_pos _

theorem compare_rate (ht : 0 < (t:ℝ)) (hu : 1 ≤ u)
    (hh : h = u * √(t:ℝ)) (hl : h ≤ t) :
    exp (-(h^2)/(4*(t+h))) ≤ residual u := by
  have hu' := zero_lt_one.trans_le hu
  have hh' : 0 < h := by rw [hh]; positivity
  rw [residual,exp_le_exp,neg_div,neg_div,neg_le_neg_iff,
    div_le_div_iff₀ (by positivity) (by positivity),congrArg (· ^ 2) hh,mul_pow,sq_sqrt ht.le]
  linarith only [mul_le_mul_of_nonneg_left hl hu'.le,mul_le_mul_of_nonneg_right
    (show u ≤ u^2 by nlinarith) ht.le,mul_pos hu' ht]

theorem comparison {ρ : Timeline} (h₁ : Controlled t r a C ρ) (h₂ : Controlled s t a C ρ)
    (ha : 0 ≤ a) (hx : |(x:ℝ)| ≤ a*t) (hl : observed r x ρ ≤ k)
    (hr : (k:ℝ) ≤ observed s x ρ + 1) (hu : 1 ≤ u) (ht : 1 ≤ (t:ℝ))
    (he : (t:ℝ)-r = u*√(t:ℝ)) (he' : (s:ℝ)-t = u*√(t:ℝ))
    (hs : (s:ℝ) ≤ 2*t) :
    |observed t x ρ - k| ≤ (C+5)*u*√(t:ℝ) := by
  have h₀ := one_le_sqrt.mpr ht
  have hst : (t:ℝ) ≤ s := sub_nonneg.mp (he'.symm ▸ (by positivity : 0 ≤ u*√(t:ℝ)))
  have hs' : √(s:ℝ) ≤ 2*√(t:ℝ) :=
    sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,sq_sqrt t.coe_nonneg];linarith⟩
  have h₃ := h₁ x hx
  have h₄ := h₂ x (hx.trans (mul_le_mul_of_nonneg_left hst ha))
  rw [he] at h₃
  rw [he'] at h₄
  unfold observed at *
  have hm := le_mul_of_one_le_left (sqrt_nonneg (t:ℝ)) hu
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem levels (hk : Anchor t x k) (ha : 0 ≤ a) (hx : |(x:ℝ)| ≤ a*t)
    (ht : 1 ≤ (t:ℝ)) (hu : 1 ≤ u) (hh : h = u * √(t:ℝ)) (hl : h ≤ t)
    (he : (r:ℝ) + h = t) (he' : (t:ℝ) + h = s)
    (h₁ : Except process (2*residual u) (Controlled t r a C))
    (h₂ : Except process (2*residual u) (Controlled s t a C)) :
    Except (clocks t) (6*residual u) fun ω => |score0 0 x ω - k| ≤ (C+5)*u*√(t:ℝ) := by
  have hp := zero_lt_one.trans_le ht
  have hh' : 0 < h := by rw [hh];positivity
  have hd := compare_rate hp hu hh hl
  have h₃ := (hk.early hh' he).mono hd
  rw [he'] at hd
  have h₄ := (hk.late hh' he').mono hd
  have hpre := ((h₁.and h₂).and (h₃.and h₄)).imp
    (Q := fun ρ => |observed t x ρ - k| ≤ (C+5)*u*√(t:ℝ)) fun ρ hρ =>
      comparison hρ.1.1 hρ.1.2 ha hx hρ.2.1 hρ.2.2 hu ht
        (by linarith) (by linarith) (by linarith)
  have hf : Measurable fun ω => |score0 0 x ω - (k:ℝ)| := by fun_prop
  have hm : MeasurableSet {ω | ¬|score0 0 x ω - k| ≤ (C+5)*u*√(t:ℝ)} :=
    (measurableSet_le hf measurable_const).compl
  unfold Comparison.Endpoint.Except
  rw [← (initial_law t).measureReal_preimage hm.nullMeasurableSet]
  exact hpre.trans (by linarith only)

end
end KPZ.Baseline
