module

public import KPZ.Comparison.Endpoint.Compact
public import KPZ.Comparison.Endpoint.Contraction

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}

def Panels (t : ℝ≥0) (c α D C p r : ℝ) : Prop :=
  ∀ b : Bool,
    Except (clocks t) (C*exp (-r)) (Bounds b t c α (slabError C p r t)) ∧
    Except (clocks t) (C*exp (-r)) (fun ω => ∀ z : ℤ, |(z : ℝ)| ≤ D*spatialWidth t →
      cost b t ω 0 z ≤ C*r^p*beta t) ∧
    ∀ u ≤ t, ∀ z : ℤ, Except (clocks u) (C*exp (-r))
      (fun ω => ∀ y, -(C*r^p*beta t) ≤ cost b u ω z y)

theorem Hypotheses.panels (h : Hypotheses) (hu : Uniform c) (hD : 1 ≤ D)
    (hα : 0 < α) (hα' : α ≤ 1/2) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ r : ℝ,
      1 ≤ r → r ≤ (t : ℝ)^δ → ∀ s : ℝ≥0, t ≤ s → Panels s c α D C p r := by
  obtain ⟨C,p,δ,hC,hp,hδ,h₁⟩ := hu α hα hα'
  obtain ⟨A,q,hA,_,h₂⟩ := h.absolute hD
  obtain ⟨B,d,hB,_,h₃⟩ := h.bottom
  let H := max C (max A B)
  let P := max p (max q d)
  have hA' : A ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hB' : B ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hq : q ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have hd : d ≤ P := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨H,P,δ,hC.trans_le (le_max_left _ _),hp.trans_le (le_max_left _ _),hδ,?_⟩
  obtain ⟨t₀,h₁⟩ := eventually_atTop.mp h₁
  filter_upwards [eventually_ge_atTop t₀]
    with t he r hr hr' s hs b
  have hr'' := hr'.trans (rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr hs) hδ.le)
  refine ⟨?_,?_,?_⟩
  · apply ((h₁ s (he.trans hs) r hr hr'' b).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)).imp
    exact fun _ h => h.mono (larger_error s hC (le_max_left _ _) (le_max_left _ _) hr)
  · apply ((h₂ s r hr b 0).mono (mul_le_mul_of_nonneg_right hA' (exp_pos _).le)).imp
    intro ω hw z hz
    exact ((le_abs_self _).trans (hw z (by simpa))).trans
      (mul_le_mul_of_nonneg_right (power_mono hr hA.le hA' hq) (beta_pos _).le)
  · intro u hu z
    apply ((h₃ s u hu r hr b z).mono (mul_le_mul_of_nonneg_right hB' (exp_pos _).le)).imp
    exact fun _ h y => (neg_le_neg
      (mul_le_mul_of_nonneg_right (power_mono hr hB.le hB' hd) (beta_pos _).le)).trans (h y)

theorem base_cut (hc : 0 < c) (ht : 0 < t) (ht' : t ≤ T) (hM : 1 ≤ M)
    (hu : T ≤ M*t) (hC : 0 < C) (hr : 1 ≤ r)
    (h₁ : Panels t c α D C p r) (h₂ : Panels T c α D C p r)
    (b : Bool) (a : ℝ) (hz : |(z:ℝ)| ≤ D*spatialWidth T) :
    Except process (3*C*exp (-r))
      (Confined b a T t z (1+(2*M*C*r^p+C*r^p+1)/lowerFactor c)) := by
  have h₃ := ((h₁ b).1.pull (piece_law b a t)).and
    (((h₂ b).2.1.pull (piece_law b a T)).and
      (((h₂ (!b)).2.2 (T-t) tsub_le_self z).pull (piece_law b (a+t) (T-t))))
  apply (h₃.mono (by ring_nf; exact le_rfl : _ ≤ 3*C*exp (-r))).imp
  rintro ρ ⟨hp,hg,hs⟩ y hy
  have he := hs y
  rw [cost_not] at he
  apply hp.radius_bound ht hc hy.first
  have h₀ := zero_lt_one.trans_le hr
  have hf := (beta_mono (ht.trans_le ht') hu).trans (beta_scale_upper ht hM)
  have hh := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ C*r^p)
  unfold slabError
  linarith only [hh,he,hg z hz,hy.bound]

end
end KPZ.Comparison.Endpoint
