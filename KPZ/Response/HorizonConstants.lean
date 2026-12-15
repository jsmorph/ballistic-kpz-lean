module

public import KPZ.Response.HorizonSlope

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

open Coarse

open Comparison.Motion

def allowance (U : ℝ) := 4*(1+(surcharge+2)*U)

theorem allowance_pos {U : ℝ} (h : 0 < U) : 0 < allowance U := by
  have hs := surcharge_pos
  unfold allowance
  positivity

def boxSize (d : ComparisonData) (F L : ℝ) (k l t : ℕ) :=
  F*(1+1+(1+2*L^t)+(d.level k l)^d.p)

theorem boxSize_pos (d : ComparisonData) {F L : ℝ} (hF : 1 ≤ F) (hL : 0 < L) (k l t : ℕ) :
    0 < boxSize d F L k l t := by
  have hp := zero_lt_one.trans_le hF
  have hq := zero_lt_one.trans_le (d.level_ge k l)
  unfold boxSize
  positivity

variable {d : ComparisonData} {g : Descent} {F L R : ℝ}

theorem allowance_small (g : Descent) (d : ComparisonData) (hF : 1 ≤ F) (hL : 0 < L)
    (hR : 1 ≤ R) :
    ∀ᶠ t : ℕ in atTop, ∀ l j : ℕ, j ≤ t+3 →
      2*R*(1+g.K*allowance (d.uniform (g.index l j) l (boxSize d F L (g.index l j) l t))) ≤ 2^t := by
  obtain ⟨U,hU,h⟩ := uniform_power g d hF hL
  have hp := zero_lt_one.trans_le hR
  have hs := surcharge_pos
  filter_upwards [h,powers (2*R*(1+g.K*allowance U)) d.p,eventually_ge_atTop 1]
    with t ht h₀ h₁ l j hj
  have h₂ := ht hj (boxSize_pos d hF hL (g.index l j) l t).le le_rfl
  have h₃ := one_le_rpow (show 1 ≤ (t:ℝ) by exact_mod_cast h₁) (zero_le_one.trans d.exponent)
  refine le_trans ?_ h₀
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ R*g.K*(surcharge+2)),
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ R),
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ R*g.K)]

structure Constants (d : ComparisonData) (g : Descent) where
  J : ℕ
  F : ℝ
  L : ℝ
  R : ℝ
  large : 1 ≤ F
  scale : 0 < L
  radial : 1 ≤ R
  control : Confinement d surcharge F
  distance : Radial (1/2) R
  shape : ∀ ⦃t : ℕ⦄ ⦃r : ℝ≥0⦄, 0 < r → angularWidth r ≤ 1/2 →
      ∀ ⦃x : ℝ⦄, |x| ≤ 2^t*spatialWidth r → bill (1/2) r x ≤ L^t*beta r
  start : ∀ l j : ℕ, 2*(g.K:ℝ)^3 *
    (F*(1+1+(1+4*speed)+(d.level (g.index l (j+3)) l)^d.p)) ≤ 2^(j+J)
  next : ∀ l j : ℕ,
    2*R*(1+g.K*allowance (d.uniform (g.index l j) l
      (boxSize d F L (g.index l j) l (j+J)))) ≤ 2^(j+J)

theorem constants (he : d.ε = g.ε) : Nonempty (Constants d g) := by
  obtain ⟨F,hF,hf⟩ := confinement (show d.ε ≤ 1/2 by linarith only [he,g.step.small])
    surcharge_pos.le
  obtain ⟨L,hL,hl⟩ := shape_power
  obtain ⟨R,hR,hr⟩ := cone_half.distance Range.estimates.window
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((g.start_size d hF).and (allowance_small g d hF hL hR))
  exact ⟨J,F,L,R,hF,hL,hR,hf,hr,hl,fun l j =>
    (hJ (j+J) (by omega)).1 l (j+3) (by omega),
    fun l j => (hJ (j+J) (by omega)).2 l j (by omega)⟩

end Shell

end Coordinates

end Response

end
end KPZ
