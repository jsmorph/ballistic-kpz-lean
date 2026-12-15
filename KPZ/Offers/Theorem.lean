module

public import KPZ.Offers.Rescale

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Comparison.Endpoint
variable {κ θ ζ ρ δ b C₀ : ℝ}

def Conclusion (N s t : ℝ≥0) (M p : ℝ) : Prop :=
  (∀ J : Prizes, (J.indices.card:ℝ) ≤ M →
    SmallInterval J N (beta s) p ∧
    Except process p (Simultaneous J N (beta s) (p*spatialWidth t))) ∧
  (∀ J P : Prizes, (J.indices.card:ℝ) ≤ M → (P.indices.card:ℝ) ≤ M →
    Separated J P (spatialWidth t) → ∀ τ : ℝ,
    (clocks N).real {ω | |J.free ω-P.free ω-τ| ≤ beta s} ≤ p)

private theorem conclude {s t N : ℝ≥0} (ht : 0 < t) (hp : p < 1)
    (h : ∀ J : Prizes, (J.indices.card:ℝ) ≤ 2*M →
      SmallInterval J N (beta s) p ∧ Except process p
        (Simultaneous J N (beta s) (p*spatialWidth t))) :
    Conclusion N s t M p := by
  constructor
  · intro J hJ
    exact h J (by linarith [Nat.cast_nonneg (α := ℝ) J.indices.card])
  intro J P hJ hP hsep τ
  apply separated hsep (mul_lt_of_lt_one_left (spatialWidth_pos ht) hp) _ τ
  intro v
  exact (h _ ((Nat.cast_le.mpr (combine_card J P v)).trans
    (by rw [Nat.cast_add]; linarith))).2

theorem uniform (hk : 0 < κ) (hk' : κ < 1) (C₀ : ℝ) :
    ∃ θ₀ c : ℝ, 0 < θ₀ ∧ 0 < c ∧ ∀ᶠ n : ℝ≥0 in atTop, ∀ {θ ζ : ℝ} {N : ℝ≥0},
      θ+ζ ≤ θ₀ → n ≤ N → N ≤ n^(1+ζ) →
      Conclusion N (n^(1-κ)) (n^(1-θ)) ((n:ℝ)^C₀) ((n:ℝ)^(-c)) := by
  obtain ⟨b,_,hb⟩ := offer_exponent hk C₀
  obtain ⟨ρ,δ,hρ,_,hd,h⟩ := uniform_ratio b
  obtain ⟨U₀,h₀⟩ := eventually_atTop.mp h
  refine ⟨κ*ρ,κ*δ,by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,hb,Diameter.power_large hk U₀] with n hn hn' hu θ ζ N hθ hN hN'
  let s := n^(1-κ)
  let t := n^(1-θ)
  let U := (N:ℝ)/s
  obtain ⟨hs,hU,hr⟩ := ratio_scale hk' hn.le hN
  have ht : 0 < t := NNReal.coe_pos.mp (by rw [show (t:ℝ) = (n:ℝ)^(1-θ) from NNReal.coe_rpow _ _]
                                           exact rpow_pos_of_pos (zero_lt_one.trans hn) _)
  have hv := ratio_ceiling hn.le hU hr hN' hρ hθ
  have hp := ratio_probability hn.le hU hd
  have hp' : (n:ℝ)^(-(κ*δ)) < 1 :=
    rpow_lt_one_of_one_lt_of_neg hn (neg_lt_zero.mpr (mul_pos hk hd))
  apply conclude ht hp'
  intro J hJ
  obtain ⟨ha,hg⟩ := h₀ U (hu.trans hU) hs hr hv (hJ.trans (hn' U hU))
    (beta_pos s).le le_rfl
  refine ⟨fun τ => (ha τ).trans hp,?_⟩
  apply (hg.mono hp).imp
  intro ξ h d hd α β hα hβ x y hx hy
  exact (h hd hα hβ hx hy).trans (mul_le_mul_of_nonneg_right hp (spatialWidth_pos ht).le)

/-- Theorem 23.1 and the two-list consequence, uniform in the offers and their sites.
The diameter bound also compares opposite sides of the same ring. -/
theorem theorem_23_1 (hk : 0 < κ) (hk' : κ < 1/2) (C₀ : ℝ) :
    ∃ θ ζ c : ℝ, 0 < θ ∧ 0 < ζ ∧ 0 < c ∧ ∀ᶠ n : ℝ≥0 in atTop,
      (n:ℝ)^(-κ/2)*beta n ≤ beta (n^(1-κ)) ∧ ∀ N : ℝ≥0, n ≤ N → N ≤ n^(1+ζ) →
      Conclusion N (n^(1-κ)) (n^(1-θ)) ((n:ℝ)^C₀) ((n:ℝ)^(-c)) := by
  have hk₁ : κ < 1 := by linarith
  obtain ⟨θ,c,hθ,hc,h⟩ := uniform hk hk₁ C₀
  refine ⟨θ/2,θ/2,c,half_pos hθ,half_pos hθ,hc,?_⟩
  filter_upwards [smaller_slack hk hk₁,h] with n hn hu
  exact ⟨hn,fun _ hl hr => hu (by linarith) hl hr⟩

end
end KPZ.Offers
