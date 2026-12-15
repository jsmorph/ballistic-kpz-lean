module

public import KPZ.Comparison.Motion.Range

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

def Travels (A D G : ℝ) (S : Set ℝ) (n : ℝ≥0) (r : ℝ) (ρ : Timeline) :=
  ∀ {a d e f : ℝ} {i o j k : ℤ} {Δ : ℝ}, Problem S n A a d i o ρ →
    Portion S a d e f i o j k Δ ρ → Allowance n (spanScale e f) r Δ →
      |(k:ℝ)-j| ≤ D*bracket n (spanScale e f) r^G*spatialWidth (spanScale e f)

theorem displacement (hh : Endpoint.Hypotheses) (hs : Step q B κ ε)
    (hw : ∀ᶠ t : ℝ≥0 in atTop, B*angularWidth (κ*t) ≤ angularWidth t)
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hp : 1 ≤ p) :
    ∃ D G : ℝ, 1 ≤ D ∧ p ≤ G ∧ ∀ {S : Set ℝ} {n : ℝ≥0} {r : ℝ} {ρ : Timeline},
      Stable S κ → Region q ε A C p H S n r ρ → Travels A D G S n r ρ := by
  obtain ⟨L,hL,hl⟩ := hs.cone.distance hh.window
  obtain ⟨F,δ,hF,hδ,T,hT,h₀⟩ := expand_bound (H := H) hh.angle hs hw hA hC hp hl hL
  let J := 2*(speed*((T:ℝ)+1)+C)
  let D := max F (L*(1+J))
  let G := max p (1/δ)
  have hD : F ≤ D := le_max_left _ _
  have hD' : L*(1+J) ≤ D := le_max_right _ _
  have hG : p ≤ G := le_max_left _ _
  have hG' : 1/δ ≤ G := le_max_right _ _
  have hg := zero_lt_one.trans_le (hp.trans hG)
  refine ⟨D,G,hF.trans hD,hG,?_⟩
  intro S n r ρ hS h a d e f i o j k Δ hv hx hΔ
  let t := spanScale e f
  let R := bracket n t r
  have ht := spanScale_one e f
  have hr : 1 ≤ R := h.tail.trans (bracket_ge _ _ _)
  have h₁ := spatialWidth_pos (spanScale_pos e f)
  by_cases hu : T ≤ t ∧ R ≤ (t:ℝ)^δ
  · have he : spanScale e f = duration e f := by
      apply max_eq_right
      have h₁ : 1 < max 1 (duration e f) := hT.trans_le hu.1
      exact ((lt_max_iff.mp h₁).resolve_left (lt_irrefl _)).le
    have hb : T ≤ duration e f := he ▸ hu.1
    have hb' : bracket n (duration e f) r ≤ (duration e f:ℝ)^δ := he ▸ hu.2
    have hv' := h₀ hS h hv hx (by rwa [he] at hΔ) hb hb'
    rw [← he] at hv'
    exact hv'.trans (mul_le_mul_of_nonneg_right
      (power_mono hr (zero_le_one.trans hF) hD hG) h₁.le)
  have hj := (hx.sites hv h.coherent h.localized hΔ.total).1
  have h₂ := short_bill h hs.cone (by linarith only [hs.small]) (hx.slab hv) hj hx.path
    hG (large_parameter hδ hG' hr hu)
  have h₃ : |(k:ℝ)-j| ≤ L*(1+J)*R^G*spatialWidth t :=
    Radial.bound hl hL ht hr hg h₂
  have hr' := zero_lt_one.trans_le hr
  exact h₃.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hD' (by positivity)) h₁.le)

end
end KPZ.Comparison.Motion
