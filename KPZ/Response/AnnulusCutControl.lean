module

public import KPZ.Response.AnnulusEnvelope

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open Truncation Marks
open scoped ENNReal

def small (n : ℝ≥0) := ((n:ℝ)^16)⁻¹

def failure (n : ℝ≥0) := ((small n)^2)^2

structure CutControl (n : ℝ≥0) (L : ℝ) where
  B : ℝ
  D : ℝ
  large : 8 ≤ (n:ℝ)
  nonneg : 0 ≤ D
  clip : 4+3*D ≤ L
  scale : 0 < B
  total : B*(2*small n)*(∑' x, wide n x)*(n:ℝ)^2 ≤ 1
  norm : ∀ s t : ℝ≥0, (t:ℝ) ≤ (n:ℝ)^2 →
    ∀ x, NormBound ((clocks s).prod (clocks t)) (weightBound x) 4 B
  bad : ∀ s t : ℝ≥0, (s:ℝ) ≤ (n:ℝ)^2 → (t:ℝ) ≤ (n:ℝ)^2 →
    ∀ x, ((clocks s).prod (clocks t)).real (exception n x D) ≤
      ((small n)^2 * envelope n x)^2

theorem cut_control (ha : AngularContraction) (hc : Fields.CenteredTail)
    (hg : BetaGrowth) (hs : SuperlinearLoss) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℝ≥0 in atTop, Nonempty (CutControl n ((log (n:ℝ))^b)) := by
  obtain ⟨b,C,hb,hC,h⟩ := slope_control ha hc hg hs
  obtain ⟨B,hB,hW⟩ := weight_four
  obtain ⟨K,hK,hk⟩ := wide_sum
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine ⟨b,hb,?_⟩
  filter_upwards [h,ht.eventually_ge_atTop 8,ht.eventually_ge_atTop (B*2*K),
    decay (√(3+C)) 32] with n h hn hn' hd
  change 8 ≤ (n:ℝ) at hn
  change B*2*K ≤ (n:ℝ) at hn'
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  have hn₀ := zero_lt_one.trans_le hn₁
  obtain ⟨D,hD,hL,h⟩ := h
  refine ⟨B*(n:ℝ)^4,D,hn,hD,hL _ le_rfl,by positivity,?_,hW n hn₁,?_⟩
  · unfold small
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hk n hn₁) (by positivity : 0 ≤ B*(n:ℝ)^4*(2*((n:ℝ)^16)⁻¹)))
      (sq_nonneg _))
    field_simp
    exact hn'.trans (le_self_pow₀ hn₁ (by decide))
  · intro s t hs ht x
    have herr : Truncation.errorScale n C ≤ (small n)^2 := by
      unfold small Truncation.errorScale
      rw [inv_pow,← pow_mul]
      refine le_trans ?_ hd
      gcongr
      norm_num
    exact (exception_bound hn hs hC (h _ ht) x).trans
      (pow_le_pow_left₀ (mul_nonneg (errorScale_nonneg _ _) (envelope_pos _ _).le)
        (mul_le_mul_of_nonneg_right herr (envelope_pos _ _).le) _)

end Annulus

end Coordinates

end Response

end
end KPZ
