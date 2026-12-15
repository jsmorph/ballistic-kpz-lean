module

public import KPZ.Drift.Dual

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}
variable {j : ℝ → ℝ} {n m : ℕ}

namespace Parabola

theorem constants (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (hd : CostLimit κ d)
    (hj : LinearCurrent σ ν j) :
    (∀ p, j p = p^2/4) ∧ (∀ x, d x = x^2) := by
  have h₁ (p : ℝ) : j p = p^2*j 1 := by
    have hs := symmetric hρ hl h hV hj p
    rw [even hρ hl hd hj p,even hρ hl hd hj 1] at hs
    linarith
  have hp : 0 < j 1 := by
    have ht := (dual hρ hl hd hj 2).1 (mem_range_self 1)
    rw [hd.unit hl.large,h₁ 2] at ht
    linarith
  have h₂ (x : ℝ) : d x = x^2/(4*j 1) := by
    obtain ⟨⟨p,he⟩,hb⟩ := conjugate hρ hl hd hj x
    dsimp only at he
    rw [h₁] at he
    apply le_antisymm
    · rw [le_div_iff₀ (by positivity)]
      rw [← he]
      linarith only [sq_nonneg (2*p*j 1-x)]
    have ht := hb (mem_range_self (x/(2*j 1)))
    rw [h₁ (x/(2*j 1))] at ht
    exact le_trans (le_of_eq (by field_simp;ring)) ht
  have h₃ := h₂ 1
  rw [hd.unit hl.large,eq_div_iff (by positivity)] at h₃
  have h₄ : j 1 = 1/4 := by linarith
  exact ⟨fun p => by rw [h₁,h₄];ring,fun x => by rw [h₂,h₄];ring⟩

theorem identity (hl : Converges ρ κ A₀ W₀ σ ν) (hd : CostLimit κ d)
    (hf : ∀ x, d x = x^2) (τ : Time) :
    A₀ τ * τ.val = (W₀ τ)^2 := by
  have ht : 0 < τ.val := τ.property
  rw [← hd.units hl τ,hf]
  field_simp

private theorem cube (ha : 0 < a) (hb : 0 < b)
    (he : a*u=b^2) (hc : 0 < c) (hC : 0 < C) (h₁ : c*a^2 ≤ b) (h₂ : b ≤ C*a^2) :
    u/C^2 ≤ a^3 ∧ a^3 ≤ u/c^2 ∧ u^2/C ≤ b^3 ∧ b^3 ≤ u^2/c := by
  have h₃ := pow_le_pow_left₀ (mul_pos hc (sq_pos_of_pos ha)).le h₁ 2
  have h₄ := pow_le_pow_left₀ hb.le h₂ 2
  rw [← he] at h₃ h₄
  have h₅ : (a*u)^2 = (b^2)^2 := congrArg (fun x => x^2) he
  refine ⟨?_,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ ha
    linarith only [h₄]
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ ha
    linarith only [h₃]
  · rw [div_le_iff₀ hC]
    apply le_of_mul_le_mul_left _ hb
    linarith only [congrArg (C * ·) h₅,mul_le_mul_of_nonneg_right h₂ (sq_nonneg u)]
  · rw [le_div_iff₀ hc]
    apply le_of_mul_le_mul_left _ hb
    linarith only [congrArg (c * ·) h₅,mul_le_mul_of_nonneg_right h₁ (sq_nonneg u)]

theorem ratios (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V)
    (he : ∀ τ : Time, A₀ τ * τ.val = (W₀ τ)^2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ τ : Time,
      τ.val/C^2 ≤ (A₀ τ)^3 ∧ (A₀ τ)^3 ≤ τ.val/c^2 ∧
      τ.val^2/C ≤ (W₀ τ)^3 ∧ (W₀ τ)^3 ≤ τ.val^2/c := by
  obtain ⟨c,C,hc,hC,hb⟩ := scale_window hρ hl h
  have hv := NNReal.coe_pos.mpr hV
  refine ⟨c/V,C/V,by positivity,by positivity,fun τ => ?_⟩
  apply cube (hl.height_pos _) (hl.width_pos _) (he τ)
    (by positivity) (by positivity)
  · rw [div_mul_eq_mul_div,div_le_iff₀' hv]
    exact (hb τ).1
  rw [div_mul_eq_mul_div,le_div_iff₀' hv]
  exact (hb τ).2

end Parabola

end
end KPZ.Drift
