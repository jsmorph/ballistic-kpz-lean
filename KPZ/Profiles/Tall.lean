module

public import KPZ.Profiles.Gap

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

def tall (s : ℝ≥0) (D a : ℝ) : Set Profile :=
  {w | ∃ x : ℤ, |(x:ℝ)| ≤ D*spatialWidth s ∧ a*beta s < |value x w|}

theorem measurable_tall (s : ℝ≥0) (D a : ℝ) : MeasurableSet (tall s D a) := by
  simp only [tall,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun i => (show MeasurableSet { _w : Profile | |(i:ℝ)| ≤ D*spatialWidth s} by
    by_cases hi : |(i:ℝ)| ≤ D*spatialWidth s <;> simp [hi]).inter
    (measurableSet_lt measurable_const (continuous_value i).abs.measurable)

theorem gap_le_value {z : Trajectory} (hz : Regular (noise z (-(s:ℝ),0)))
    (hm : Maximizes (-(s:ℝ)) 0 x 0 z) :
    gap s z ≤ value x (state (-(s:ℝ)) z) := by
  obtain ⟨k,hk,he⟩ := hm
  have h : (k:ℝ) ≤ HeightMoments.free (fromPast s z) := by
    have hk' : passageScore 0 x (reverse (noise z (-(s:ℝ),0))) = ↑k := hk
    rw [← score0_eq hk']
    exact score0_le_seed (hz.2 0) x
  unfold gap flat value
  rw [he,← H_from_origin]
  linarith only [h]

theorem tall_probability (hρ : StationarySlopes ρ) (hu : BetaUpperGrowth) :
    ∃ D a p : ℝ, 0<D ∧ 0<a ∧ 0<p ∧ ∀ s : ℝ≥0, 1≤s →
      p ≤ (ρ : Measure Profile).real (tall s D a) := by
  obtain ⟨a,p,ha,hp,hg⟩ := gap_lower hρ hu
  obtain ⟨C,hC,hf⟩ := (stationary_intrinsic hρ).1
  have he := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at he
  obtain ⟨u,hu',hu⟩ := ((eventually_ge_atTop 1).and
    (he.eventually (gt_mem_nhds (half_pos hp)))).exists
  let D := C*u^C
  refine ⟨D,a,p/2,mul_pos hC (rpow_pos_of_pos (by linarith) _),ha,half_pos hp,fun s hs => ?_⟩
  let far := {z | ∃ x, Maximizes (-(s:ℝ)) 0 x 0 z ∧ D*spatialWidth s < |(x:ℝ)|}
  let large := state (-(s:ℝ)) ⁻¹' tall s D a
  have hm : (joint hρ).real {z | a*beta s < gap s z} ≤ (joint hρ).real (far ∪ large) := by
    apply PressureBlocks.real_mono_ae
    filter_upwards [maximizing_exists hρ (neg_nonpos.mpr s.coe_nonneg),
      noise_regular hρ (-(s:ℝ)) 0] with z h1 h2 hz
    obtain ⟨x,hx⟩ := h1 0
    rcases lt_or_ge (D*spatialWidth s) |(x:ℝ)| with hx'|hx'
    · exact Or.inl ⟨x,hx,hx'⟩
    · exact Or.inr ⟨x,hx',lt_of_lt_of_le hz ((gap_le_value h2 hx).trans (le_abs_self _))⟩
  have ht := ((hg s hs).trans hm).trans (measureReal_union_le _ _)
  have h1 : (joint hρ).real far ≤ p/2 := (hf s hs u hu').trans (le_of_lt hu)
  have h2 : (joint hρ).real large = (ρ : Measure Profile).real (tall s D a) :=
    (state_law hρ (-(s:ℝ))).measureReal_preimage (measurable_tall _ _ _).nullMeasurableSet
  linarith only [ht,h1,h2]

end
end KPZ.Profiles
