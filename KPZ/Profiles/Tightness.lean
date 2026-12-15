module

public import KPZ.Profiles.Interpolation

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

theorem line_increment (hρ : StationarySlopes ρ) (hL : 1 ≤ L)
    (hp : 1 ≤ p₀) (hp' : p₀ ≠ ∞) (hα : 0 < α) (hα' : α ≤ 1) (hR : 0 < R)
    (hg : ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t → beta s ≤ R*((s:ℝ)/t)^α*beta t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, |u| ≤ L → |v| ≤ L →
      eLpNorm (fun w => scaled n w u - scaled n w v) p₀ (ρ : Measure Profile) ≤
        ENNReal.ofReal (C * dist u v ^ α) := by
  obtain ⟨C,hC,hc⟩ := grid_increment hρ (show 1 ≤ 2*L+2 by linarith) hp hp' hα hR hg
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    ((spatialWidth_tendsto beta_growth).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hn hw
  change 1 ≤ spatialWidth n at hw
  have hw' := zero_lt_one.trans_le hw
  intro u v hu hv
  have h : Pairs (ρ : Measure Profile) p₀ (spatialWidth n * u) (spatialWidth n * v)
      1 (C * dist u v ^ α) (coord n) (coord n) := by
    intro i j hi hj a ha ha' hd
    rw [one_mul] at hd
    have hij : |(i:ℝ)-j| ≤ (2*L+2)*spatialWidth n := by
      linarith only [hw,abs_sub (i:ℝ) (j:ℝ),Intrinsic.corner_size hw' hi hu,
        Intrinsic.corner_size hw' hj hv]
    exact weighted_norm hC.le dist_nonneg hα hα' ha ha' (weighted_dist hw' hd)
      (hc n hn i j hij)
  rw [mul_assoc]
  simpa only [one_smul] using! h.bound hp zero_le_one (by positivity)

theorem line_moment (hρ : StationarySlopes ρ) (hL : 1 ≤ L)
    (hp : 1 ≤ p) (hα : 0 < α) (hα' : α ≤ 1) (hR : 0 < R)
    (hg : ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t → beta s ≤ R*((s:ℝ)/t)^α*beta t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, |u| ≤ L → |v| ≤ L →
      (∫⁻ f, ENNReal.ofReal (dist (f u) (f v) ^ p) ∂(lineLaw ρ n : Measure Line)) ≤
        ENNReal.ofReal (C * dist u v ^ (α*p)) := by
  obtain ⟨C,hC,h⟩ := line_increment hρ hL (ENNReal.one_le_ofReal.mpr hp)
    ENNReal.ofReal_ne_top hα hα' hR hg
  refine ⟨C^p,by positivity,?_⟩
  filter_upwards [h] with n hn u v hu hv
  rw [lineLaw_eq,lintegral_map (by fun_prop) (measurable_scaled _),rpow_mul dist_nonneg,
    ← mul_rpow hC.le (by positivity)]
  simp only [Real.dist_eq (scaled n _ u)]
  exact Intrinsic.moment_of_norm (((ContinuousMap.measurable_eval u).comp (measurable_scaled n)).sub
    ((ContinuousMap.measurable_eval v).comp (measurable_scaled n)))
      (zero_lt_one.trans_le hp) (by positivity) (hn _ _ hu hv)

theorem tight (hρ : StationarySlopes ρ) :
    IsTightMeasureSet (range fun n => (lineLaw ρ n : Measure Line)) := by
  obtain ⟨α,R,hα,hα',hR,hg⟩ := Intrinsic.short_growth
  let p := 2/α
  have hp : 1 ≤ p := (le_div_iff₀ hα).mpr (by linarith)
  have hq : 1 < α*p := by rw [show p = _ from rfl,mul_div_cancel₀ _ hα.ne']; norm_num
  apply isTightMeasureSet_of_local_increment_moments (d := 1) (by decide)
    (fun x _ => x) (Isometry.of_dist_eq dist_pi_const) (lineLaw ρ) p (α*p)
    (zero_lt_one.trans_le hp) (by simpa)
  intro K hk hne
  obtain ⟨L,hL⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hk.isBounded
  have hb (o : K) : |(o:ℝ)| ≤ max 1 L := by
    have ho := Metric.mem_closedBall.mp (hL o.property)
    rw [Real.dist_eq,sub_zero] at ho
    exact ho.trans (le_max_right _ _)
  obtain ⟨C,hC,h⟩ := line_moment hρ (le_max_left 1 L) hp hα hα' hR hg
  obtain ⟨o⟩ := hne.to_subtype
  let B := max C (C * dist (o:ℝ) 0 ^ (α*p))
  have hB : 0 ≤ B := hC.le.trans (le_max_left _ _)
  let B₀ : ℝ≥0 := ⟨B,hB⟩
  refine ⟨o,B₀,?_⟩
  filter_upwards [h] with n hn
  refine ⟨?_,fun u v => (hn u v (hb u) (hb v)).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))⟩
  have ho := hn o 0 (hb o) (by simp)
  rw [lineLaw_eq,lintegral_map (by fun_prop) (measurable_scaled _)] at ho
  have hm : Measurable (fun f : Line => ENNReal.ofReal (|f o| ^ p)) :=
    ((continuous_abs.measurable.comp (ContinuousMap.measurable_eval (o:ℝ))).pow_const p).ennreal_ofReal
  rw [lineLaw_eq,lintegral_map hm (measurable_scaled _),ENNReal.coe_nnreal_eq]
  have h' := ho.trans (ENNReal.ofReal_le_ofReal (show C*dist (o:ℝ) 0^(α*p) ≤ (B₀:ℝ) from le_max_right _ _))
  simpa only [scaled_zero,dist_zero_right,Real.norm_eq_abs] using! h'

end
end KPZ.Profiles
