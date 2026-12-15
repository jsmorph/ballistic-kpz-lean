module

public import KPZ.Response.CoarseMoment

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open Band

open scoped ENNReal

variable {W : Set Tile} {E B U : Set Input} {θ M τ : ℝ≥0∞}

def prob (W : Set Tile) (E : Set Input) (y : Input) :=
  law {x | fill W y x ∈ E}

def likely (W : Set Tile) (E : Set Input) (θ : ℝ≥0∞) :=
  {y | θ ≤ prob W E y}

theorem prob_measurable (hE : MeasurableSet E) (W : Set Tile) :
    Measurable (prob W E) :=
  measurable_measure_prodMk_left (ν := law)
    (hE.preimage (fill_measurable W measurable_fst measurable_snd))

theorem likely_measurable (hE : MeasurableSet E) (W : Set Tile) (θ : ℝ≥0∞) :
    MeasurableSet (likely W E θ) :=
  measurableSet_le measurable_const (prob_measurable hE W)

theorem likely_outside (W : Set Tile) (E : Set Input) (θ : ℝ≥0∞) :
    Depends Wᶜ (likely W E θ) := by
  intro y z h
  have he : fill W y = fill W z := by
    funext w i
    by_cases hi : i ∈ W
    · simp [hi]
    simp [hi,h (show i ∈ Wᶜ from hi)]
  simp only [likely,prob,Set.mem_ofPred_eq,he]

theorem prob_integral (hE : MeasurableSet E) (hU : MeasurableSet U) (hd : Depends Wᶜ U) :
    (∫⁻ y in U, prob W E y ∂law) = law (U ∩ E) := by
  let f := fun p : Input × Input => fill W p.1 p.2
  have hf : MeasurePreserving f (law.prod law) law :=
    measurePreserving_fst.comp (swap_law W)
  rw [← hf.measure_preimage (hU.inter hE).nullMeasurableSet,
    Measure.prod_apply ((hU.inter hE).preimage hf.measurable),← lintegral_indicator hU]
  refine lintegral_congr fun y => ?_
  have he : ∀ x, f (y,x) ∈ U ↔ y ∈ U := fun x => hd (fill_eqOn_compl W y x)
  by_cases hy : y ∈ U
  · rw [Set.indicator_of_mem hy]
    exact congrArg law (Set.ext fun x => show fill W y x ∈ E ↔ f (y,x) ∈ U ∩ E from
      ⟨fun hx => ⟨(he x).mpr hy,hx⟩,fun hx => hx.2⟩)
  have hh : Prod.mk y ⁻¹' (f ⁻¹' (U ∩ E)) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => hy ((he x).mp hx.1)
  rw [Set.indicator_of_notMem hy,hh,measure_empty]

theorem likely_bound (hE : MeasurableSet E) (hU : MeasurableSet U)
    (hd : Depends Wᶜ U) (θ : ℝ≥0∞) :
    θ * law (U ∩ likely W E θ) ≤ law (U ∩ E) := by
  have hi := mul_meas_ge_le_lintegral₀ (μ := law.restrict U)
    (prob_measurable hE W).aemeasurable θ
  rw [Measure.restrict_apply' hU,Set.inter_comm,prob_integral hE hU hd] at hi
  exact hi

variable {ι : Type} {s : Finset ι} {A : ι → Set Input}

theorem total_integral (h : ∀ i ∈ s, MeasurableSet (A i)) (U : Set Input) :
    (∫⁻ y in U, count s A y ∂law) = ∑ i ∈ s, law (U ∩ A i) := by
  simpa using count_integral h U (g := fun _ => 1) measurable_const

theorem count_cauchy (h : ∀ i ∈ s, MeasurableSet (A i))
    (hm : moment s U A 2 ≤ M * law U) (hb : law (U ∩ B) ≤ τ * law U) :
    (∫⁻ y in U ∩ B, count s A y ∂law) ≤ (M * τ) ^ (1/2:ℝ) * law U := by
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq (law.restrict (U ∩ B))
    Real.HolderConjugate.two_two (measurable_count h).aemeasurable
      (g := fun _ => 1) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.rpow_two,one_pow,lintegral_const,one_mul,
    Measure.restrict_apply_univ] at hc
  have he : (∫⁻ y in U ∩ B, count s A y ^ 2 ∂law) ≤ M * law U :=
    (lintegral_mono' (Measure.restrict_mono_set law Set.inter_subset_left) le_rfl).trans hm
  apply hc.trans
  apply (mul_le_mul' (ENNReal.rpow_le_rpow he (by norm_num : (0:ℝ) ≤ 1/2))
    (ENNReal.rpow_le_rpow hb (by norm_num : (0:ℝ) ≤ 1/2))).trans
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),mul_mul_mul_comm,← sq,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_natCast_mul]
  norm_num

/-- The projection estimate (enc-project), with conditional versions
defined by refilling the selected tiles. -/
theorem project {V : ι → Set Tile} (h : ∀ i ∈ s, MeasurableSet (A i))
    (hm : moment s U A 2 ≤ M * law U) (hB : MeasurableSet B)
    (hb : law (U ∩ B) ≤ τ * law U) (hU : MeasurableSet U)
    (hd : ∀ i ∈ s, Depends (V i)ᶜ U) (θ : ℝ≥0∞) :
    θ * (∑ i ∈ s, law (U ∩ likely (V i) (B ∩ A i) θ)) ≤
      (M*τ)^(1/2:ℝ) * law U := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i hi =>
    likely_bound (hB.inter (h i hi)) hU (hd i hi) θ)).trans ?_
  simp_rw [← Set.inter_assoc]
  rw [← total_integral h]
  exact count_cauchy h hm hb

theorem project_half {V : ι → Set Tile} (h : ∀ i ∈ s, MeasurableSet (A i))
    (hm : moment s U A 2 ≤ M * law U) (hB : MeasurableSet B)
    (hb : law (U ∩ B) ≤ τ * law U) (hU : MeasurableSet U)
    (hd : ∀ i ∈ s, Depends (V i)ᶜ U) :
    (∑ i ∈ s, law (U ∩ likely (V i) (B ∩ A i) (1/2))) ≤
      2*(M*τ)^(1/2:ℝ) * law U := by
  have he := mul_le_mul_right (project h hm hB hb hU hd (1/2)) (2:ℝ≥0∞)
  rw [← mul_assoc,ENNReal.mul_div_cancel (by norm_num) (by finiteness),one_mul,← mul_assoc] at he
  exact he

end Coarse

end Coordinates

end Response

end
end KPZ
