module

public import KPZ.Equilibrium.Sampling
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

namespace KPZ.Equilibrium

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem coordinate_tight (i : ℤ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ K : Set ℤ, IsCompact K ∧ ∀ n, average n {y | y i ∉ K} ≤ (ε : ℝ≥0∞) := by
  obtain ⟨C,hC,hb⟩ := average_bound
  have hp := NNReal.coe_pos.mpr hε
  obtain ⟨N,hN⟩ := exists_nat_gt (C / ε)
  have hn := (div_pos hC hp).trans hN
  refine ⟨Set.Icc (-(N : ℤ)) N,isCompact_Icc,?_⟩
  intro n
  let E := {y : Profile | (N : ℝ) ≤ |(y i : ℝ)|}
  have he : {y : Profile | y i ∉ Set.Icc (-(N : ℤ)) N} ⊆ E := by
    intro y hy
    change y i ∉ Set.Icc (-(N : ℤ)) N at hy
    change (N : ℝ) ≤ |(y i : ℝ)|
    rw [← Int.cast_natCast,← Int.cast_abs,Int.cast_le]
    exact le_of_not_gt fun h => hy (abs_le.mp h.le)
  apply le_trans (measure_mono he)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top,ENNReal.coe_toReal]
  have hm : (N : ℝ) * (average n).real E ≤ C :=
    (mul_meas_ge_le_integral_of_nonneg (f := fun y : Profile => |(y i : ℝ)|)
      (Eventually.of_forall fun _ => abs_nonneg _) (average_slope n i).1.abs N).trans (hb n i)
  exact le_of_mul_le_mul_left (hm.trans ((div_lt_iff₀ hp).mp hN).le) hn

theorem tight_average : IsTightMeasureSet (Set.range average) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℤ
  choose K hK hM using fun i => coordinate_tight i (hδ i)
  refine ⟨{y | ∀ i, y i ∈ K i},isCompact_pi_infinite hK,?_⟩
  rintro _ ⟨n,rfl⟩
  have he : {y : Profile | ∀ i, y i ∈ K i}ᶜ ⊆ ⋃ i, {y | y i ∉ K i} := by
    intro y hy
    exact Set.mem_iUnion.mpr (not_forall.mp hy)
  exact (measure_mono he).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum (fun i => hM i n)).trans hδ'.le))

structure Limit (π : ProbabilityMeasure Profile) (φ : ℕ → ℕ) : Prop where
  subsequence : StrictMono φ
  weak : Tendsto (sample ∘ φ) atTop (𝓝 π)

theorem exists_limit : ∃ π φ, Limit π φ := by
  have h : IsCompact (closure (Set.range sample)) := by
    apply isCompact_closure_of_isTightMeasureSet
    have he : {((μ : ProbabilityMeasure Profile) : Measure Profile) | μ ∈ Set.range sample} =
        Set.range average := by
      ext m
      constructor
      · rintro ⟨_,⟨n,rfl⟩,rfl⟩
        exact ⟨n,rfl⟩
      · rintro ⟨n,rfl⟩
        exact ⟨sample n,⟨n,rfl⟩,rfl⟩
    rw [he]
    exact tight_average
  obtain ⟨π,_,φ,hφ,hw⟩ := h.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨π,φ,hφ,hw⟩

variable {π : ProbabilityMeasure Profile} {φ : ℕ → ℕ}

theorem Limit.test (h : Limit π φ) (f : BoundedContinuousFunction Profile ℝ) :
    Tendsto (fun n => ∫ y, f y ∂average (φ n)) atTop
      (𝓝 (∫ y, f y ∂(π : Measure Profile))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.weak f

theorem Limit.preserve (h : Limit π φ) {g : Profile → Profile} (hg : Continuous g)
    (hflat : ∀ s, MeasurePreserving g (flatLaw s) (flatLaw s)) :
    MeasurePreserving g (π : Measure Profile) (π : Measure Profile) := by
  refine ⟨hg.measurable,?_⟩
  have : IsProbabilityMeasure ((π : Measure Profile).map g) :=
    ⟨by rw [Measure.map_apply hg.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F := f.compContinuous ⟨g,hg⟩
  rw [integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique (h.test F) ((h.test f).congr ?_)
  intro n
  rw [average_integral _ (fun _ => f.integrable _),average_integral _ (fun _ => F.integrable _)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (integral_preserving (hflat _) f.continuous.measurable).symm

theorem Limit.shift (h : Limit π φ) (a : ℤ) :
    MeasurePreserving (shift a) (π : Measure Profile) (π : Measure Profile) :=
  h.preserve (continuous_shift a) fun s => flat_shift s a

theorem Limit.reflect (h : Limit π φ) (a : ℤ) :
    MeasurePreserving (reflect a) (π : Measure Profile) (π : Measure Profile) :=
  h.preserve (continuous_reflect a) fun s => flat_reflect s a

end
end KPZ.Equilibrium
