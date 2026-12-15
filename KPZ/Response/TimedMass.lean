module

public import KPZ.Response.ActiveSites
public import KPZ.Response.IntegratedError

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks

namespace Experiment

open Truncation
open scoped ENNReal

def cutMass (N : ℝ≥0) (s : ℝ) (F : ℤ → Slices → ℝ) :=
  ∫⁻ p, ∑' z, ENNReal.ofReal (F z p) ∂cutsLaw N s

def timeMass (N : ℝ≥0) (I : Set ℝ) (F : ℤ → Slices → ℝ) :=
  ∫⁻ s in I, cutMass N s F

def clipped (e : Experiment) (n : ℝ≥0) (L : ℝ) (z : ℤ) (p : Slices) :=
  e.clipX n L z p + e.clipY n z p

variable {e : Experiment} {n N : ℝ≥0} {L : ℝ} {I : Set ℝ} {p : Slices}

theorem clipped_measurable (e : Experiment) (n : ℝ≥0) (L : ℝ) (z : ℤ) :
    Measurable (e.clipped n L z) :=
  (e.clipX_measurable n L z).add (e.clipY_measurable n z)

theorem clipped_nonneg (e : Experiment) (n : ℝ≥0) (hL : 0 ≤ L) (z : ℤ) (p : Slices) :
    0 ≤ e.clipped n L z p := add_nonneg (e.clipX_nonneg _ hL _ _) (e.clipY_nonneg _ _ _)

theorem clipped_le (e : Experiment) (n : ℝ≥0) (hL : 0 ≤ L) (hp : Marked p) (z : ℤ) :
    e.clipped n L z p ≤ e.combined z p := add_le_add (e.clipX_le _ hL hp _) (e.clipY_le _ _ _)

theorem clipped_sum (he : e.Separated) (hL : 1 ≤ L) (hp : Marked p) (n : ℝ≥0) :
    ∑' z, ENNReal.ofReal (e.clipped n L z p) ≤ ENNReal.ofReal (6*L^2) := by
  rw [tsum_eq_sum (s := sites n) (fun z hz => by simp [clipped,clipX,clipY,hz]),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => e.clipped_nonneg n (zero_le_one.trans hL) i p)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (cut_mass he hp hL (sites n)))
  exact le_of_eq (Finset.sum_congr rfl (fun z hz => by simp [clipped,clipX,clipY,hz]))

theorem clipped_at_cut (he : e.Separated) (hL : 1 ≤ L) (n N : ℝ≥0) (s : ℝ) :
    cutMass N s (e.clipped n L) ≤ ENNReal.ofReal (6*L^2*(cutsLaw N s).real e.active) := by
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 6*L^2),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),← setLIntegral_const,
    ← lintegral_indicator e.active_measurable]
  apply lintegral_mono_ae
  filter_upwards [marked_at N s] with p hp
  by_cases ha : p ∈ e.active
  · rw [Set.indicator_of_mem ha]
    exact clipped_sum he hL hp n
  have hz (z : ℤ) : ENNReal.ofReal (e.clipped n L z p) = 0 :=
    ENNReal.ofReal_eq_zero.mpr ((e.clipped_le n (zero_le_one.trans hL) hp z).trans
      (not_lt.mp (fun h => ha ⟨z,h⟩)))
  simp [hz]

theorem cutMass_measurable (N : ℝ≥0) {F : ℤ → Slices → ℝ} (hm : ∀ z, Measurable (F z)) :
    Measurable (fun s => cutMass N s F) :=
  (Measure.measurable_lintegral (Measurable.tsum fun z =>
    (hm z).ennreal_ofReal)).comp (measurable_cutsLaw _)

theorem timeMass_combined (e : Experiment) (hI : I ⊆ Set.Ioc (0:ℝ) N) (n : ℝ≥0) (L : ℝ) :
    timeMass N I e.combined ≤ timeMass N I (e.clipped n L) + weightMass N (e.discarded n L) := by
  refine le_trans ?_ (add_le_add le_rfl (show timeMass N I (e.discarded n L) ≤ _ from
    lintegral_mono_set hI))
  rw [timeMass,timeMass,timeMass,← lintegral_add_left (cutMass_measurable _ (e.clipped_measurable _ _))]
  apply lintegral_mono
  intro s
  simp only [cutMass]
  rw [← lintegral_add_left (Measurable.tsum fun z => (e.clipped_measurable n L z).ennreal_ofReal)]
  apply lintegral_mono
  intro p
  dsimp only
  rw [← tsum_add]
  refine tsum_le_tsum fun z => ?_
  rw [show e.combined z p = e.clipped n L z p + e.discarded n L z p by
    unfold combined clipped discarded; ring]
  exact ENNReal.ofReal_add_le

theorem timeMass_bound {d : ℝ} {F : ℤ → Slices → ℝ} (hI : I ⊆ Set.Ioc (0:ℝ) N)
    (hm : MeasurableSet I) (h : ∀ s ∈ I, cutMass N s F ≤ ENNReal.ofReal d) :
    timeMass N I F ≤ ENNReal.ofReal (d*N) := by
  rw [ENNReal.ofReal_mul' (by positivity : 0 ≤ (N:ℝ)),show ENNReal.ofReal (N:ℝ) =
    volume (Set.Ioc (0:ℝ) N) by simp]
  refine le_trans ?_ (mul_le_mul_right (measure_mono hI) (ENNReal.ofReal d))
  rw [← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_mem hm).mono h)

end Experiment

end Response

end
end KPZ
