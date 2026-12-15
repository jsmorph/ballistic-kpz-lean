module

public import KPZ.Reference.Parabola
public import KPZ.Reference.Oscillation

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ} {ε : ℝ}

open Comparison.Endpoint Drift.Parabola

theorem payoff_tail (hb : Brownian.Law σ 2) (hq : QuadraticShape Q) (hε : 0 < ε) :
    ∃ K r : ℝ, 0 < K ∧ ∀ (τ : Time) (u : ℝ), 1 ≤ u →
      Except (σ.prod Q : Measure Pair) (K*exp (-u)) (fun w => ∀ x : ℝ,
        |payoff τ w x + x^2/τ.val| ≤ ε*(x^2/τ.val) + K*canonicalHeight τ*u^r) := by
  obtain ⟨B,b,hB,hb',h₁⟩ := hq _ (half_pos hε)
  obtain ⟨C,c,L,hC,hh,hL,h₂⟩ := (wide_tail hb).growth canonicalHeight_pos
    canonicalWidth_pos (half_pos zero_lt_one)
  obtain ⟨D,d,hD,hd,h₃⟩ := profile_error hC hh (half_pos hε)
  let H := B*2^b
  let K := max (L+B) (D+H)
  have hB' := zero_lt_one.trans_le hB
  have hD' := zero_lt_one.trans_le hD
  have hH : 0 < H := by unfold H; positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,max d b,hK,fun t u hu => ?_⟩
  have hf := (h₂ t 0 u hu).pull (measurePreserving_fst (ν := (Q : Measure Passage)))
  have hg := (h₁ t 0 u hu).pull (measurePreserving_snd (μ := (σ : Measure Line)))
  rw [ProbabilityMeasure.toMeasure_prod]
  apply ((hf.and hg).mono (show _ ≤ K*exp (-u) by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)).imp
  intro w hw x
  have ha := canonicalHeight_pos t
  have hp := (hw.1 x 0 (by simpa using (canonicalWidth_pos t).le)).trans (h₃ t u x hu)
  have hr := origin_error hw.2 hB' (zero_lt_one.trans_le hb') hu x
  have he : D*u^d + H*u^b ≤ K*u^(max d b) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu
      (le_max_left _ _)) hD'.le) (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu
        (le_max_right _ _)) hH.le)
  rw [payoff,offer,show w.1 x + fieldAt w.2 0 t.val t.property x 0 - w.1 0 + x^2/t.val =
    (w.1 x-w.1 0) + (fieldAt w.2 0 t.val t.property x 0 + x^2/t.val) by ring]
  apply (abs_add_le _ _).trans
  change |fieldAt w.2 0 t.val t.property x 0 + x^2/t.val| ≤
    ε/2*(x^2/t.val) + H*u^b*canonicalHeight t at hr
  linarith only [hp,hr,mul_le_mul_of_nonneg_right he ha.le]

theorem deviation (hb : Brownian.Law σ 2) (hs : Flat.Growth σ)
    (hQ : Laws.Limit Q) (hc : Coercivity Q) (hq : QuadraticShape Q)
    (p : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ K r : ℝ, 0 < K ∧ ∀ (τ : Time) (u : ℝ), 1 ≤ u →
      Except (σ.prod Q : Measure Pair) (K*exp (-u)) (fun w =>
        |gain τ (linearDrift p) 0 w - τ.val*(p^2/4)| ≤
          ε*p^2*τ.val + K*canonicalHeight τ*u^r) := by
  obtain ⟨K,r,hK,h⟩ := payoff_tail hb hq hε
  refine ⟨K,r,hK,fun τ u hu => (h τ u hu).eventually ?_⟩
  filter_upwards [optimized hs hQ hc] with w hw he
  exact maximize_error τ.property hε hε' he (Stable.linear_max (hw τ) p)

end
end KPZ.Reference
