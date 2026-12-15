module

public import KPZ.ThreeJump.Mean

@[expose] public section

namespace KPZ.ThreeJump

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Jump
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {a b c p q r s x y z u R A B C K : ℝ} {w : Pair}

def potential (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p : ℝ) :=
  log (moment σ ν τ p 0)

theorem log_moment (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ) :
    log (moment σ ν τ p q) = potential σ ν τ p - potential σ ν τ q := by
  have hp := moment_pos h hs ha τ
  have hc (r : ℝ) := congrArg log (cycle h hs ha τ p r)
  have hc' (r : ℝ) : log (moment σ ν τ 0 p) + log (moment σ ν τ p r) +
      potential σ ν τ r = 0 := by
    rw [← Real.log_mul (hp _ _).ne' (hp _ _).ne',potential,
      ← Real.log_mul (mul_pos (hp _ _) (hp _ _)).ne' (hp _ _).ne',hc,Real.log_one]
  have he : log (moment σ ν τ p p) = 0 := by simp [moment,expectation]
  linarith only [hc' q,hc' p,he]

theorem potential_deriv (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p : ℝ) :
    HasDerivAt (potential σ ν τ) (τ.val*p^2/8) p := by
  have hb (a b : ℝ) : (a-b)/2 * average σ ν τ a b ≤
      potential σ ν τ a - potential σ ν τ b := by
    rw [← log_moment h hs ha]
    exact average_le_log h hs ha τ a b
  have hc := continuous_average h τ
  have he : average σ ν τ p p / 2 = τ.val*p^2/8 := by rw [average_self h]; ring
  have ht : Tendsto (fun y => y) (𝓝[≠] p) (𝓝 p) := nhdsWithin_le_nhds
  have hp : Tendsto (fun y => average σ ν τ y p / 2) (𝓝[≠] p) (𝓝 (τ.val*p^2/8)) := by
    rw [← he]
    exact ((hc.tendsto (p,p)).comp (ht.prodMk_nhds tendsto_const_nhds)).div_const _
  have hq : Tendsto (fun y => average σ ν τ p y / 2) (𝓝[≠] p) (𝓝 (τ.val*p^2/8)) := by
    rw [← he]
    exact ((hc.tendsto (p,p)).comp (tendsto_const_nhds.prodMk_nhds ht)).div_const _
  have hl := hp.min hq
  have hu := hp.max hq
  rw [min_self] at hl
  rw [max_self] at hu
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show y ≠ p from hy) with h'|h'
    · exact min_le_of_right_le ((le_div_iff_of_neg (sub_neg.mpr h')).mpr
        (by linarith only [hb p y]))
    exact min_le_of_left_le ((le_div_iff₀ (sub_pos.mpr h')).mpr
      (by linarith only [hb y p]))
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field]
  rcases lt_or_gt_of_ne (show y ≠ p from hy) with h'|h'
  · exact le_max_of_le_left ((div_le_iff_of_neg (sub_neg.mpr h')).mpr
      (by linarith only [hb y p]))
  exact le_max_of_le_right ((div_le_iff₀ (sub_pos.mpr h')).mpr
    (by linarith only [hb p y]))

theorem jump (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ) :
    (∫ w, exp ((p-q)/2 * gain τ (kink p q 0) 0 w) ∂(σ.prod ν : Measure Pair)) =
      exp (τ.val / 24 * (p^3 - q^3)) := by
  have ht (x : ℝ) : HasDerivAt (phase τ) (τ.val*x^2/8) x := by
    convert (((hasDerivAt_id' x).pow 3).const_mul τ.val).div_const 24 using 1
    · rfl
    norm_num
    ring
  have hd (x : ℝ) : HasDerivAt (potential σ ν τ - phase τ) 0 x := by
    simpa using (potential_deriv h hs ha τ x).sub (ht x)
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) p q
  simp only [Pi.sub_apply,phase] at he
  change moment σ ν τ p q = _
  rw [← Real.exp_log (moment_pos h hs ha τ p q),log_moment h hs ha]
  congr 1
  linarith only [he]

end
end KPZ.ThreeJump
