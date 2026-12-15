module

public import KPZ.Response.HorizonLevel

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

variable {g : Descent} {l j t : ℕ} {x s : ℝ} {r : ℝ≥0}

theorem Descent.gentle (g : Descent) (J : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ j : ℕ, 64*g.A*angularWidth (g.stage l (j+1)) ≤
        angularWidth (g.stage l j) ∧
      g.A*2^(j+J)*angularWidth (g.stage l j) ≤ 1/2 := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 g.shrink
  obtain ⟨U,hU⟩ := eventually_atTop.1
    (Range.estimates.window.angle_small (g.A*2^J) (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [dyad_tendsto.eventually_ge_atTop R,dyad_tendsto.eventually_ge_atTop U]
    with l hl hl'
  have h (j : ℕ) : 64*g.A*angularWidth (g.stage l (j+1)) ≤ angularWidth (g.stage l j) := by
    rw [stage_succ_nnreal]
    exact hR _ (hl.trans (dyad_mono (g.index_ge l j)))
  intro j
  refine ⟨h j,?_⟩
  induction j with
  | zero =>
    rw [zero_add]
    exact hU _ (hl'.trans (dyad_mono (g.index_ge l 0)))
  | succ j ih =>
    rw [Nat.succ_add,pow_succ]
    have hn := angularWidth_pos (dyad_pos (g.index l (j+1)))
    have h₁ : 2*angularWidth (g.stage l (j+1)) ≤ angularWidth (g.stage l j) := by
      change 0 < angularWidth (g.stage l (j+1)) at hn
      linarith only [h j,hn,mul_le_mul_of_nonneg_right g.step.factor hn.le]
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_left h₁ (mul_nonneg g.factor.le
        (pow_nonneg zero_le_two (j+J)))).trans ih)

theorem scaled_speed (hr : 0 < r) (hs : s = r) (hx : |x| ≤ 2^t*spatialWidth r) :
    |x/s| ≤ 2^t*angularWidth r := by
  rw [hs,abs_div,abs_of_pos (NNReal.coe_pos.mpr hr),div_le_iff₀ (NNReal.coe_pos.mpr hr)]
  rw [spatialWidth] at hx
  linarith only [hx]

theorem shape_power :
    ∃ L : ℝ, 0 < L ∧ ∀ ⦃t : ℕ⦄ ⦃r : ℝ≥0⦄, 0 < r → angularWidth r ≤ 1/2 →
      ∀ ⦃x : ℝ⦄, |x| ≤ 2^t*spatialWidth r → bill (1/2) r x ≤ L^t*beta r := by
  obtain ⟨L,hL,h⟩ := cone_half.doubling Range.estimates.window
  refine ⟨L,hL,?_⟩
  intro t r hr ha x hx
  have hv := angularWidth_pos hr
  have hn := NNReal.coe_pos.mpr hr
  have h₁ (k : ℕ) : continued (1/2) (2^k*angularWidth r) ≤
      L^k*(beta r/(r:ℝ)) := by
    induction k with
    | zero =>
      rw [pow_zero,pow_zero,one_mul,one_mul,
        Comparison.Shape.inside (show |angularWidth r| ≤ 1/2 by rwa [abs_of_pos hv])]
      exact loss_width_le (beta_div_pos hr).le
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
      exact (h _).trans (mul_le_mul_of_nonneg_left ih hL.le)
  have h₂ := cone_half.monotone ((scaled_speed hr rfl hx).trans (le_abs_self _))
  exact (mul_le_mul_of_nonneg_left (h₂.trans (h₁ t)) hn.le).trans_eq (by field_simp)

theorem small_speed (hg : g.A*2^t*angularWidth r ≤ 1/2) (hr : 0 < r)
    (hs : s = r) (hx : |x| ≤ 2^t*spatialWidth r) :
    g.A*|x/s| ≤ 1/2 ∧ |x| ≤ s/4 ∧ angularWidth r ≤ 1/2 := by
  have h := scaled_speed hr hs hx
  have h₁ := mul_le_mul_of_nonneg_left h g.factor.le
  have h₂ := mul_le_mul_of_nonneg_right g.step.factor (abs_nonneg (x/s))
  have h₃ := le_mul_of_one_le_left (angularWidth_pos hr).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := t))
  refine ⟨by linarith only [h₁,hg],?_,?_⟩
  · have h₄ : |x/s| ≤ 1/4 := by linarith only [h₁,h₂,hg]
    have hp := hs.trans_gt (NNReal.coe_pos.mpr hr)
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at h₄
    linarith only [h₄]
  have h₄ := mul_le_mul_of_nonneg_right g.step.factor
    (mul_pos (pow_pos two_pos t) (angularWidth_pos hr)).le
  linarith only [h₃,h₄,hg]

end Shell

end Coordinates

end Response

end
end KPZ
