module

public import KPZ.Encounter.Options
public import KPZ.Response.ReadoutMass
public import KPZ.Response.EarlyMass

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration
open Response.Coordinates
open Response.Coordinates.Annulus
open Marks Experiment Real

variable {e : Experiment} {n N : ℝ≥0} {g D L R : ℝ} {I : Set ℝ}
    {F : ℤ → Slices → ℝ}

def missed (e : Experiment) (n : ℝ≥0) (D L R : ℝ) (F : ℤ → Slices → ℝ)
    (z : ℤ) : Slices → ℝ :=
  {p | Ready e n D L R z p}ᶜ.indicator (F z)

theorem missed_measurable (hm : ∀ z, Measurable (F z)) (e : Experiment)
    (n : ℝ≥0) (D L R : ℝ) (z : ℤ) : Measurable (missed e n D L R F z) :=
  (hm z).indicator (ready_measurable _ _ _ _ _ _).compl

theorem cut_loss (e : Experiment) (hI : I ⊆ Set.Ioc (0:ℝ) N) (n : ℝ≥0) (D L R : ℝ) :
    timeMass N I (missed e n D L R e.combined) ≤
      timeMass N I (missed e n D L R (e.clipped n L)) + weightMass N (e.discarded n L) := by
  refine le_trans ?_ (add_le_add le_rfl (show timeMass N I (e.discarded n L) ≤ _ from
    lintegral_mono_set hI))
  have hm := missed_measurable (e.clipped_measurable n L) e n D L R
  rw [timeMass,timeMass,timeMass,← lintegral_add_left (cutMass_measurable _ hm)]
  apply lintegral_mono
  intro s
  simp only [cutMass]
  rw [← lintegral_add_left (Measurable.tsum fun z => (hm z).ennreal_ofReal)]
  apply lintegral_mono
  intro p
  dsimp only
  rw [← tsum_add]
  refine tsum_le_tsum fun z => ?_
  by_cases hh : Ready e n D L R z p
  · simp [missed,hh]
  simp only [missed,Set.indicator_of_mem (show p ∈ {p | Ready e n D L R z p}ᶜ from hh)]
  rw [show e.combined z p = e.clipped n L z p + e.discarded n L z p by
    unfold combined Experiment.clipped discarded; ring]
  exact ENNReal.ofReal_add_le

def failed (e : Experiment) (N n : ℝ≥0) (D L R : ℝ) (I : Set ℝ) :=
  {q : Sample | q.1.2 ∈ I ∧ ¬Ready e n D L R q.1.1 (cuts N q)}

theorem failed_measurable (e : Experiment) (N n : ℝ≥0) (D L R : ℝ) (hI : MeasurableSet I) :
    MeasurableSet (failed e N n D L R I) := by
  have hm : MeasurableSet {p : ℤ × Slices | Ready e n D L R p.1 p.2} :=
    by
      rw [show {p : ℤ × Slices | Ready e n D L R p.1 p.2} =
          ⋃ z : ℤ, {z} ×ˢ {p | Ready e n D L R z p} by ext; simp]
      exact MeasurableSet.iUnion fun _ =>
        (measurableSet_singleton _).prod (ready_measurable _ _ _ _ _ _)
  exact (hI.preimage measurable_fst.snd).inter (hm.compl.preimage (site_measurable N))

theorem mass_failed (e : Experiment) (N n : ℝ≥0) (D L R : ℝ)
    (hI : MeasurableSet I) (hi : I ⊆ Set.Ioc (0:ℝ) N) :
    mass e N (failed e N n D L R I) = timeMass N I (missed e n D L R e.combined) := by
  have hm := missed_measurable e.combined_measurable e n D L R
  have he : volume.restrict I = (volume.restrict (Set.Ioc (0:ℝ) N)).restrict I := by
    rw [Measure.restrict_restrict hI,Set.inter_eq_self_of_subset_left hi]
  rw [mass_eq _ _ (failed_measurable _ _ _ _ _ _ hI),timeMass,
    he,← lintegral_indicator hI]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  by_cases h : a ∈ I
  · rw [Set.indicator_of_mem h,cutMass,lintegral_tsum
      (fun i => (hm i).ennreal_ofReal.aemeasurable)]
    apply tsum_congr
    intro z
    rw [← (cuts_law N (c := (z,a)) ha).lintegral_comp (hm z).ennreal_ofReal]
    apply lintegral_congr
    intro y
    by_cases hh : Ready e n D L R z (cuts N ((z,a),y))
    · simp [failed,missed,hh]
    · rw [Set.indicator_of_mem (show ((z,a),y) ∈ failed e N n D L R I from ⟨h,hh⟩)]
      simp [missed,Coordinates.density,hh,Coordinates.site]
  · have hh (z : ℤ) (y : Input) : ((z,a),y) ∉ failed e N n D L R I := fun h' => h h'.1
    simp [Set.indicator_of_notMem (hh _ _),Set.indicator_of_notMem h]

theorem good_mass {ρ τ : ℝ} (hn : 8 ≤ (n:ℝ)) (hN : n ≤ N)
    (he : e.Admissible ⌊(n:ℝ)^2⌋₊ g) (hD : 0 ≤ D) (hL : 4+3*D ≤ L)
    (hρ : 0 < ρ) (hR : R = τ*spatialWidth (n^(1-ρ/2))) :
    ∃ U : Set Sample, MeasurableSet U ∧
      mass e N Uᶜ ≤ timeMass N (early n (ρ/8)) e.combined +
        timeMass N (Set.Ioc ((N:ℝ)/2) N) e.combined +
        timeMass N (Set.Icc ((n:ℝ)^(1-ρ/8)) ((N:ℝ)/2)) (missed e n D L R e.combined) ∧
      ∀ q ∈ U, Bulk e n N ρ τ L q := by
  subst R
  let B := (n:ℝ)^(1-ρ/8)
  let I := Set.Icc B ((N:ℝ)/2)
  let R := τ*spatialWidth (n^(1-ρ/2))
  let V := {q : Sample | ¬Marked (cuts N q)}
  let T := toMeasurable (mass e N) V
  let U := {q : Sample | q.1.2 ∈ I} ∩ (failed e N n D L R I)ᶜ ∩ Tᶜ
  have hm : MeasurableSet I := measurableSet_Icc
  have h₀ : 0 < B := rpow_pos_of_pos (by linarith) _
  have hi : I ⊆ Set.Ioc (0:ℝ) N := fun _ h => ⟨h₀.trans_le h.1,h.2.trans (half_le_self N.coe_nonneg)⟩
  have h₂ : mass e N T = 0 := by
    rw [show T = toMeasurable (mass e N) V by rfl,measure_toMeasurable]
    exact withDensity_absolutelyContinuous (markedLaw N) _
      (ae_iff.mp (Experiment.site_marked (site_law N)))
  have h₃ : ∀ᵐ q ∂mass e N, q ∉ T := by rwa [ae_iff,show {q | ¬q ∉ T} = T by ext; simp]
  refine ⟨U,((hm.preimage measurable_fst.snd).inter
    (failed_measurable _ _ _ _ _ _ hm).compl).inter (measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · have hh₁ : Set.Iic B ∩ Set.Ioc (0:ℝ) N = early n (ρ/8) := by
      have hh := early_subset (by linarith : 1 ≤ (n:ℝ)) (by positivity : 0 < ρ/8) hN
      exact Set.Subset.antisymm (fun _ h => ⟨h.2.1,h.1⟩) (fun _ h => ⟨h.2,hh h⟩)
    have hh₂ : Set.Ioi ((N:ℝ)/2) ∩ Set.Ioc (0:ℝ) N = Set.Ioc ((N:ℝ)/2) N :=
      Set.Subset.antisymm (fun _ h => ⟨h.1,h.2.2⟩)
        (fun _ h => ⟨h.1,lt_of_le_of_lt (by positivity) h.1,h.2⟩)
    rw [← hh₁,← hh₂,← mass_time _ _ measurableSet_Iic,← mass_time _ _ measurableSet_Ioi,
      ← mass_failed _ _ _ _ _ _ hm hi]
    apply le_trans _ ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    apply measure_mono_ae
    filter_upwards [h₃] with q hq hnq
    by_cases ht : q.1.2 ≤ B
    · exact Or.inl (.inl ht)
    by_cases hs : (N:ℝ)/2 < q.1.2
    · exact Or.inl (.inr hs)
    exact Or.inr (of_not_not fun h => hnq ⟨⟨⟨(lt_of_not_ge ht).le,le_of_not_gt hs⟩,h⟩,hq⟩)
  · intro q hq
    obtain ⟨⟨ht,hf⟩,hm⟩ := hq
    have hr : Ready e n D L R q.1.1 (cuts N q) := of_not_not fun h => hf ⟨ht,h⟩
    have hp : Marked (cuts N q) := of_not_not fun h => hm (subset_toMeasurable (mass e N) V h)
    exact hr.bulk hn he hD hL hp ht.1 ht.2

end
end KPZ.Encounter
