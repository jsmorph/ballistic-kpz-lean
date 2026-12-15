module

public import KPZ.Comparison.Motion.Descent

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}
  {κ : ℝ≥0} {m : ℕ}

theorem Portion.large (hx : Portion S a d e f i o j k Δ ρ) (h : Region q ε A C p H S n r ρ)
    (hp : Problem S n A a d i o ρ) (hA : 1 ≤ A) (hK : 2 ≤ K)
    (hΔ : Δ ≤ beta (duration e f)) (hR : bracket n (duration e f) r ≤ R)
    (hF : (H+H)*(A*(2*K)) ≤ F) (hl : d-a ≤ 2*K*(f-e)) :
    |(k:ℝ)-j| ≤ F*R^p*spatialWidth (duration e f) := by
  have ht := span_pos hx.time
  have hn := zero_lt_one.trans_le h.horizon
  have hK' : 1 ≤ A*(2*K) := one_le_mul_of_one_le_of_one_le hA (by linarith)
  have h₁ : (n:ℝ) ≤ A*(2*K)*(duration e f) := by
    rw [span hx.time.le,mul_assoc]
    exact hp.long.trans (mul_le_mul_of_nonneg_left hl (zero_le_one.trans hA))
  have h₂ := compare_width hn ht hK' h₁
  have h₃ := beta_mono ht (show duration e f ≤ spanScale e f from le_max_right _ _)
  obtain ⟨h₄,h₅⟩ := h.sites hp hx (hΔ.trans h₃)
  have h₆ := bracket_ge n (duration e f) r
  have h₇ := (zero_lt_one.trans_le h.tail)
  have h₈ := zero_lt_one.trans_le h.radius
  have h₉ := zero_lt_one.trans_le h.power
  have h₁₀ := spatialWidth_pos ht
  refine (h₄.diff h₅).trans ?_
  calc
    _ ≤ (H*r^p+H*r^p)*(A*(2*K)*spatialWidth (duration e f)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (H+H)*(A*(2*K))*r^p*spatialWidth (duration e f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hF (Real.rpow_le_rpow h₇.le (h₆.trans hR) h₉.le)
        (by positivity) (le_trans (mul_nonneg (by positivity) (zero_le_one.trans hK')) hF))
      h₁₀.le

theorem iterate (hs : Step q B κ ε) (h : Region q ε A C p H S n r ρ)
    (hp : Problem S n A a d i o ρ) (hA : 1 ≤ A)
    (hS : Stable S κ) (hl : Radial q L) (hL : 1 ≤ L)
    (hF : L*(1+4*(3*C*κ+1)) ≤ F) (hF' : (H+H)*(A*(2*κ)) ≤ F)
    (hw : ∀ s : ℝ≥0, T ≤ s → B*angularWidth (κ*s) ≤ angularWidth s)
    (hq : ∀ s : ℝ≥0, T ≤ s → B*(F*R^p)*angularWidth s ≤ q) (hT : 1 ≤ T)
    (hx : Portion S a d e f i o j k Δ ρ)
    (ht : T ≤ duration e f) (hΔ : Δ ≤ beta (duration e f))
    (hR : bracket n (duration e f) r ≤ R) (hm : d-a ≤ (2:ℝ)^m*(f-e)) :
    |(k:ℝ)-j| ≤ F*R^p*spatialWidth (duration e f) := by
  induction m generalizing e f j k with
  | zero =>
    rw [pow_zero,one_mul] at hm
    have hv := mul_le_mul_of_nonneg_right hs.ratio (sub_nonneg.mpr hx.time.le)
    exact hx.large h hp hA hs.ratio hΔ hR hF' (by linarith only [hx.time,hm,hv])
  | succ m ih =>
    rcases le_total (d-a) (2*κ*(f-e)) with h₀|h₀
    · exact hx.large h hp hA hs.ratio hΔ hR hF' h₀
    obtain ⟨g⟩ := hx.expand h.coherent hp.start hp.finish hS hs.ratio h₀
    have h₁ := g.parent_long hs.ratio
    have h₂ := span_pos hx.time
    have h₃ := hΔ.trans (beta_mono h₂ h₁)
    have h₄ := (bracket_mono h₂ h₁ n r).trans hR
    have h₅ : d-a ≤ (2:ℝ)^m*(g.finish-g.start) := by
      apply hm.trans
      rw [pow_succ,g.length,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hs.ratio (sub_nonneg.mpr hx.time.le)) (by positivity)
    have h₆ := ih g.parent (ht.trans h₁) h₃ h₄ h₅
    have h₇ : duration g.start g.finish = κ*duration e f :=
      NNReal.eq (by rw [g.duration_eq,NNReal.coe_mul])
    exact g.descend hs h hp (hT.trans ht) hΔ hl hL hF hR (by rw [h₇]; exact hw _ ht)
      (hq _ ht) h₆

end
end KPZ.Comparison.Motion
