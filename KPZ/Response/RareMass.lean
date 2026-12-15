module

public import KPZ.Response.EncounterMass

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open Truncation Trials

def base (n : ℝ≥0) : Set Center := (↑(sites n) : Set ℤ) ×ˢ Set.univ

def selected (n : ℝ≥0) : Set Points := {p | (group p).1 ∈ base n ×ˢ base n}

abbrev centerPairs (N : ℝ≥0) := (centers N).prod (centers N)

def sectionAt (S : Set Points) (c : Center × Center) := {u | packPair (c,u) ∈ S}

/-- A uniform estimate at deterministic centers, up to a center-null set. -/
def Rare (N : ℝ≥0) (S : Set Points) (ε : ℝ) :=
  ∀ᵐ c ∂centerPairs N, freshLaw.real (sectionAt S c) ≤ ε

variable {e f : Experiment} {N n : ℝ≥0} {L ε η : ℝ} {S T : Set Points}

theorem Rare.union (h : Rare N S ε) (g : Rare N T η) : Rare N (S ∪ T) (ε+η) :=
  (h.and g).mono fun c hc => (measureReal_union_le (sectionAt S c) (sectionAt T c)).trans
    (add_le_add hc.1 hc.2)

theorem Rare.subset (h : Rare N S ε) (hs : T ⊆ S) : Rare N T ε :=
  Filter.Eventually.mono h fun c hc =>
    (measureReal_mono (show sectionAt T c ⊆ sectionAt S c from fun _ hu => hs hu)).trans hc

theorem base_measurable (n : ℝ≥0) : MeasurableSet (base n) :=
  (sites n).measurableSet.prod MeasurableSet.univ

theorem selected_measurable (n : ℝ≥0) : MeasurableSet (selected n) :=
  ((base_measurable n).prod (base_measurable n)).preimage (group_law 1).measurable.fst

theorem base_measure (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ) ≤ (n:ℝ)^2) :
    centers N (base n) ≤ ENNReal.ofReal (3*(n:ℝ)^6) := by
  have h : ((sites n).card:ℝ) ≤ 3*(n:ℝ)^4 := by
    rw [sites,window_card,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ (n:ℝ)^4 by positivity),one_le_pow₀ hn (n := 4)]
  rw [base,centers,Measure.prod_prod,Measure.count_apply_finset,Measure.restrict_apply_univ,
    volume_Ioc,sub_zero,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul h hN (by positivity) (by positivity)).trans_eq
    (by ring))

theorem Rare.measure (h : Rare N S ε) (hs : MeasurableSet S)
    (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ) ≤ (n:ℝ)^2) :
    pairLaw N (S ∩ selected n) ≤ ENNReal.ofReal ε * ENNReal.ofReal (3*(n:ℝ)^6)^2 := by
  let K := base n ×ˢ base n
  have hk : MeasurableSet K := (base_measurable n).prod (base_measurable n)
  have hm := hs.inter (selected_measurable n)
  have hl := packPair_law N
  rw [← hl.measure_preimage hm.nullMeasurableSet,Measure.prod_apply (hm.preimage hl.measurable)]
  refine le_trans ?_ (mul_le_mul_right (show centerPairs N K ≤ _ from ?_) (ENNReal.ofReal ε))
  · rw [← setLIntegral_const,← lintegral_indicator hk]
    refine lintegral_mono_ae (Filter.Eventually.mono h fun c hc => ?_)
    by_cases h₀ : c ∈ K
    · rw [Set.indicator_of_mem h₀]
      refine (measure_mono (show Prod.mk c ⁻¹' (packPair ⁻¹' (S ∩ selected n)) ⊆
        sectionAt S c from fun _ hu => hu.1)).trans ?_
      exact (ofReal_measureReal (measure_ne_top freshLaw (sectionAt S c))).symm.le.trans
        (ENNReal.ofReal_le_ofReal hc)
    · rw [Set.indicator_of_notMem h₀]
      have he : Prod.mk c ⁻¹' (packPair ⁻¹' (S ∩ selected n)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hu => h₀ hu.2
      rw [he,measure_empty]
  · rw [centerPairs,Measure.prod_prod,pow_two]
    exact mul_le_mul' (base_measure hn hN) (base_measure hn hN)

theorem truncated_bound (he : e.Separated) (N n : ℝ≥0) (hL : 1 ≤ L) :
    ∀ᵐ p ∂markedLaw N, ENNReal.ofReal (truncated e N n L p) ≤ ENNReal.ofReal (6*L^2) := by
  filter_upwards [Experiment.site_marked (site_law N)] with p hp
  exact (le_tsum _ p.1.1).trans (Experiment.clipped_sum he hL hp n)

theorem product_bound (he : e.Separated) (hf : f.Separated) (N n : ℝ≥0) (hL : 1 ≤ L) :
    ∀ᵐ p ∂pairLaw N, ENNReal.ofReal (productWeight e f N n L p) ≤
      (selected n).indicator (fun _ => ENNReal.ofReal (6*L^2)^2) p := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (truncated_bound he N n hL),
    Measure.quasiMeasurePreserving_snd.ae (truncated_bound hf N n hL)] with p hp hq
  by_cases hs : p ∈ selected n
  · rw [Set.indicator_of_mem hs,productWeight,
      ENNReal.ofReal_mul (truncated_nonneg e N n (zero_le_one.trans hL) _),pow_two]
    exact mul_le_mul' hp hq
  have h : p.1.1.1 ∉ sites n ∨ p.2.1.1 ∉ sites n := by
    by_contra! hh
    exact hs ⟨⟨hh.1,Set.mem_univ _⟩,hh.2,Set.mem_univ _⟩
  rcases h with h|h <;>
    simp [Set.indicator_of_notMem hs,productWeight,truncated,Experiment.clipped,
      Experiment.clipX,Experiment.clipY,h]

theorem Rare.mass_bound (h : Rare N S ε) (hε : 0 ≤ ε) (hs : MeasurableSet S)
    (he : e.Separated) (hf : f.Separated) (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ) ≤ (n:ℝ)^2)
    (hL : 1 ≤ L) :
    (pairMass e f N n L).real S ≤ (6*L^2)^2 * (ε * (3*(n:ℝ)^6)^2) := by
  have hw := lintegral_mono_ae (ae_restrict_of_ae (s := S) (product_bound he hf N n hL))
  rw [setLIntegral_indicator (selected_measurable n),setLIntegral_const,Set.inter_comm] at hw
  have h₁ := hw.trans (mul_le_mul_right (h.measure hs hn hN) _)
  rw [Measure.real_def,pairMass,weighted,withDensity_apply _ hs]
  refine (ENNReal.toReal_mono (by finiteness) h₁).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hε,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

end Coordinates

end Response

end
end KPZ
