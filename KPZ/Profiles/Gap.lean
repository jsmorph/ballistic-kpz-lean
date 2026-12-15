module

public import KPZ.Profiles.Basic
public import KPZ.HeightMoments.Theorem

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

theorem positive_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hm : Measurable Y)
    (hl : a*b ≤ ∫ z, Y z ∂μ) (hu : NormBound μ Y 2 (D*b)) :
    (a/(2*D))^2 ≤ μ.real {z | a/2*b < Y z} := by
  let E := {z | a/2*b < Y z}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hm
  have hi : NormBound μ (E.indicator fun _ => (1:ℝ)) 2 (√(μ.real E)) := by
    refine ⟨(memLp_const _).indicator hE.nullMeasurableSet,?_⟩
    rw [← toReal_eLpNorm,eLpNorm_indicator_const hE.nullMeasurableSet
      (by norm_num) (by norm_num),eNorm_one,one_mul,← ENNReal.toReal_rpow,sqrt_eq_rpow]
    norm_num [Measure.real]
  have hprod : NormBound μ (Y * (E.indicator fun _ => (1:ℝ))) 1 (D*b*√(μ.real E)) :=
    hu.mul hi
  have h : a*b ≤ a/2*b + D*b*√(μ.real E) := by
    have hp := hprod.finite.integrable le_rfl
    apply hl.trans
    refine (integral_mono (hu.finite.integrable (by norm_num))
      ((integrable_const (a/2*b)).add hp) ?_).trans ?_
    · intro z
      dsimp only [Pi.add_apply,Pi.mul_apply]
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz,mul_one]
        exact le_add_of_nonneg_left (by positivity)
      · rw [Set.indicator_of_notMem hz,mul_zero,add_zero]
        exact le_of_not_gt hz
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hp,integral_const,probReal_univ,one_smul]
      exact add_le_add_right ((le_abs_self _).trans (hprod.mean le_rfl)) _
  have hh : a/(2*D) ≤ √(μ.real E) := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hb
    linarith
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (sq_sqrt measureReal_nonneg)

def fromPast (s : ℝ≥0) (z : Trajectory) : Slice := reverse (noise z (-(s:ℝ),0))

theorem fromPast_law (hρ : StationarySlopes ρ) (s : ℝ≥0) :
    MeasurePreserving (fromPast s) (joint hρ) (clocks s) := by
  have h := noise_clocks hρ (-(s:ℝ)) 0
  simp only [duration,zero_sub,neg_neg,Real.toNNReal_coe] at h
  exact (reverse_clocks s).comp h

def flat (s : ℝ≥0) (ω : Slice) : ℝ := HeightMoments.free ω - speed*s

@[fun_prop]
theorem measurable_flat (s : ℝ≥0) : Measurable (flat s) :=
  HeightMoments.free_range.measurable.sub measurable_const

theorem flat_bound : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ≥0, 1 ≤ s →
    NormBound (clocks s) (flat s) 2 (C*beta s) := by
  obtain ⟨C,hC,h⟩ := HeightMoments.absolute_moments 2
  refine ⟨√C,by positivity,fun s hs => ?_⟩
  refine ⟨(HeightMoments.free_range.square s).sub (memLp_const _),?_⟩
  have he := (h s hs _ HeightMoments.free_range).2
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (measurable_flat s).aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two]
  rw [← sqrt_eq_rpow]
  exact (sqrt_le_sqrt he).trans_eq (by rw [sqrt_mul hC.le,sqrt_sq (beta_pos s).le])

def gap (s : ℝ≥0) (z : Trajectory) : ℝ :=
  H 0 0 z - H (-(s:ℝ)) 0 z - flat s (fromPast s z)

theorem gap_lower (hρ : StationarySlopes ρ) (hu : BetaUpperGrowth) :
    ∃ a p : ℝ, 0<a ∧ 0<p ∧ ∀ s : ℝ≥0, 1≤s →
      p ≤ (joint hρ).real {z | a*beta s < gap s z} := by
  obtain ⟨a,ha,hm⟩ := HeightMoments.mean_lower hu
  obtain ⟨C,hC,hf⟩ := flat_bound
  obtain ⟨D,hD,hz⟩ := (stationary_intrinsic hρ).2 1 le_rfl 2 (by norm_num) (by norm_num)
  refine ⟨a/2,(a/(2*(D+C)))^2,by positivity,by positivity,fun s hs => ?_⟩
  have hw := fromPast_law hρ s
  have hi := hf s hs
  have hz' := increment_centered hρ (-(s:ℝ)) 0 0 0
  apply positive_probability ha (beta_pos s) (show 0<D+C by positivity)
  · exact ((measurable_H _ _).sub (measurable_H _ _)).sub ((measurable_flat s).comp hw.measurable)
  · have hi' : Integrable (fun z => flat s (fromPast s z)) (joint hρ) :=
      hw.integrable_comp_of_integrable (hi.finite.integrable (by norm_num))
    unfold gap
    rw [integral_sub hz'.1 hi',hz'.2,integral_preserving hw (measurable_flat s)]
    unfold flat
    rw [integral_sub (HeightMoments.free_range.integrable s) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    linarith only [hm s hs _ HeightMoments.free_range]
  · obtain ⟨_,hZ,hb⟩ := hz s hs
    have hh : NormBound (joint hρ) (fun z => H 0 0 z - H (-(s:ℝ)) 0 z) 2 (D*beta s) :=
      ⟨hZ,(le_add_of_nonneg_left lpNorm_nonneg).trans hb⟩
    rw [add_mul]
    exact hh.sub (hi.comp hw) (by norm_num)

end
end KPZ.Profiles
