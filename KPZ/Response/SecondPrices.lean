module

public import KPZ.Response.StartRestriction
public import KPZ.Response.PriceRate

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

variable {V t : ℝ≥0} {R : ℕ} {A B C K u ε e δ : ℝ}

theorem second_prices (h : PriceComparison (sampleLaw V t) (anchor (output walk t))
    (walkLaw V) walk R ε) :
    PricesClose (doubleLaw V t) (restrictedSecond t R)
      (anchor (output walk t) R ∘ Prod.fst) (anchor (output walk t) (-R) ∘ Prod.fst)
      (sampleLaw V t) (initialOutput walk t R 0)
      (walk R ∘ Prod.fst) (walk (-R) ∘ Prod.fst) ε := by
  apply h.independent_triple (Eventually.of_forall (anchor_zero _))
    (Eventually.of_forall walk_zero) (initialOutput_integrable h.left t R 0)
    (initialOutput_integrable h.right t R 0)
  · exact Eventually.of_forall fun ω =>
      sameOffers_initialOutput t ω (r := 0) (by simp) (by omega)
  · simp
  · simp

theorem walk_endpoint_norm {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hr : normalNorm V p * √(R : ℝ) ≤ B) {i : ℤ} (hi : i.natAbs = R) :
    NormBound (sampleLaw V t) (walk i ∘ Prod.fst) p B := by
  apply ((walk_norm V i hp).comp measurePreserving_fst).mono
  rw [hi]
  exact hr

theorem after_endpoint_norm {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hg : NormBound (sampleLaw V t) (gain walk t 0) p B) {i : ℤ}
    (hi : NormBound (sampleLaw V t) (walk i ∘ Prod.fst) p B) :
    NormBound (sampleLaw V t) (anchor (output walk t) i) p (3*B) := by
  have he : anchor (output walk t) i = walk i ∘ Prod.fst + (gain walk t i - gain walk t 0) := by
    funext x
    simp only [anchor,gain,Pi.add_apply,Pi.sub_apply,Function.comp_apply,walk_zero]
    ring
  rw [he,show 3*B = B+(B+B) by ring]
  exact hi.add ((gain_norm_at hg i).sub hg hp) hp

private theorem scaled_sixth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hu : 1 ≤ u) (hB : B = K * u^(ε/2) * A) (hx : NormBound μ X 6 (3*B)) :
    SixthBound μ X ((3*K)^6 * u^(3*ε) * A^6) := by
  have hu' : 0 ≤ u := by linarith
  have he : (3*B)^6 = (3*K)^6 * u^(3*ε) * A^6 := by
    rw [hB,show 3*ε = ε/2*(6:ℕ) by norm_num;ring,Real.rpow_mul_natCast hu']
    ring
  rw [← he]
  exact hx.sixth

theorem second_prices_rate (h : PriceComparison (sampleLaw V t) (anchor (output walk t))
    (walkLaw V) walk R (C*u^(-e)*A))
    (hu : 1 ≤ u) (hA : 0 < A) (hC : 0 ≤ C) (hε : 0 ≤ ε) (he : 5*ε ≤ e)
    (hB : B = K * u^(ε/2) * A) (hδ : δ ≤ B)
    (hg : NormBound (sampleLaw V t) (gain walk t 0) 6 B)
    (hg' : NormBound (sampleLaw V (t+t)) (gain walk (t+t) 0) 6 B)
    (hf : NormBound (sampleLaw V t) (gain walk t 0 - initialOutput walk t R 0) 6 δ)
    (hs : NormBound (doubleLaw V t) (secondGain t - restrictedSecond t R) 6 δ)
    (hr : normalNorm V 6 * √(R : ℝ) ≤ B) :
    |covariance (restrictedSecond t R) (afterGap t R ^ 2) (doubleLaw V t) -
      covariance (initialOutput walk t R 0) (sampleGap R ^ 2) (sampleLaw V t)| ≤
      (384*C + 128*(3*K)^6) * u^(-ε) * A^3 := by
  have hb := hg.nonneg
  have h₁ := (secondGain_bound hg hg' (by norm_num)).of_sub hs (by norm_num)
  have h₂ := hg.of_sub hf (by norm_num)
  have h₃ := walk_endpoint_norm (t := t) (by norm_num) hr (i := R) (by simp)
  have h₄ := walk_endpoint_norm (t := t) (by norm_num) hr (i := -R) (by simp)
  have h₅ := (after_endpoint_norm (by norm_num) hg h₃).comp (measurePreserving_fst (ν := clocks t))
  have h₆ := (after_endpoint_norm (by norm_num) hg h₄).comp (measurePreserving_fst (ν := clocks t))
  exact (second_prices h).covariance_rate hu hA hC (by positivity) hε he
    (scaled_sixth hu hB (h₁.mono (by linarith))) (scaled_sixth hu hB h₅)
    (scaled_sixth hu hB h₆) (scaled_sixth hu hB (h₂.mono (by linarith)))
    (scaled_sixth hu hB (h₃.mono (by linarith))) (scaled_sixth hu hB (h₄.mono (by linarith)))

/-- The finite-radius doubling error before passing from the cut covariance to `κ`. -/
theorem cutCov_double {D : ℕ} {a b : ℝ} (hD : 2*D < R)
    (h : PriceComparison (sampleLaw V t) (anchor (output walk t)) (walkLaw V) walk R
      (C*u^(-e)*A))
    (hu : 1 ≤ u) (hA : 0 < A) (hC : 0 ≤ C) (hε : 0 ≤ ε) (he : 5*ε ≤ e)
    (hB : B = K * u^(ε/2) * A) (hδ : δ ≤ B)
    (hg : NormBound (sampleLaw V t) (gain walk t 0) 6 B)
    (hg' : NormBound (sampleLaw V (t+t)) (gain walk (t+t) 0) 6 B)
    (hl : NormBound (sampleLaw V t) (gain walk t 0 - localGain t D a 0) 4 δ)
    (hl' : NormBound (sampleLaw V (t+t)) (gain walk (t+t) 0 - localGain (t+t) D b 0) 4 δ)
    (hf : NormBound (sampleLaw V t) (gain walk t 0 - initialOutput walk t R 0) 6 δ)
    (hs : NormBound (doubleLaw V t) (secondGain t - restrictedSecond t R) 6 δ)
    (hr : normalNorm V 6 * √(R : ℝ) ≤ B)
    (hr' : normalNorm V 4 * √(2*R : ℝ) ≤ B) :
    |cutCov V (t+t) R - 2*cutCov V t R| ≤
      (384*C + 128*(3*K)^6) * u^(-ε) * A^3 + 220*δ*B^2 := by
  have h₁ := hg.down (by norm_num : (4 : ℝ≥0∞) ≤ 6)
  have h₂ := hg'.down (by norm_num : (4 : ℝ≥0∞) ≤ 6)
  have h₃ := (pairGap_norm V t R (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).mono hr'
  have h₄ := (afterGap_norm h₁ h₃ (by norm_num)).mono (by linarith : B+2*B ≤ 3*B)
  have h₅ := (sampleGap_norm V t R (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).mono hr'
  have hg₂ := hg.down (by norm_num : (2 : ℝ≥0∞) ≤ 6)
  have hg₂' := hg'.down (by norm_num : (2 : ℝ≥0∞) ≤ 6)
  have hE := ends_estimate hD le_rfl hδ h₁ h₂ hl hl' hr'
  have hS := covariance_error_left (secondGain_bound hg₂ hg₂' (by norm_num)).finite
    (hs.down (by norm_num)) h₄
  have hP := second_prices_rate h hu hA hC hε he hB hδ hg hg' hf hs hr
  have hF := covariance_error_left hg₂.finite (hf.down (by norm_num)) h₅
  rw [abs_sub_comm] at hF
  rw [cutCov_split hg₂.finite hg₂'.finite,two_mul,add_sub_add_left_eq_sub]
  exact ((abs_sub_le _ _ _).trans (add_le_add hE
    ((abs_sub_le _ _ _).trans (add_le_add hS
      ((abs_sub_le _ _ _).trans (add_le_add hP hF)))))).trans_eq (by ring)

end Response

end
end KPZ
