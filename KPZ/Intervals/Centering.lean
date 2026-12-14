module

public import KPZ.Intervals.Height

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium

variable {π : ProbabilityMeasure Profile}

theorem increase_mean (hπ : StationarySlopes π) (a b : ℝ) (x : ℤ) :
    Integrable (increase a b x) (joint hπ) ∧
      (∫ z, increase a b x z ∂joint hπ) = speed * duration a b := by
  rcases le_total a b with h|h
  · have hp := state_clocks hπ h
    have hi := hp.integrable_comp_of_integrable (hπ.growth_integrable x (duration a b))
    have he := (integral_preserving hp (measurable_rise x)).trans (hπ.growth x _)
    unfold increase
    exact ⟨by simpa only [Function.comp_def] using hi,by simpa only [Function.comp_def] using he⟩
  · have he : increase a b x =ᵐ[joint hπ] fun _ => 0 :=
      (increase_zero hπ h).mono fun _ hz => hz x
    refine ⟨(integrable_zero _ _ _).congr he.symm,?_⟩
    rw [integral_congr_ae he, integral_zero,duration,
      Real.toNNReal_of_nonpos (sub_nonpos.mpr h),NNReal.coe_zero,mul_zero]

theorem level_mean (hπ : StationarySlopes π) (t : ℝ) :
    Integrable (level t) (joint hπ) ∧ (∫ z, level t z ∂joint hπ) = speed * t := by
  obtain ⟨h1,e1⟩ := increase_mean hπ 0 t 0
  obtain ⟨h2,e2⟩ := increase_mean hπ t 0 0
  refine ⟨h1.sub h2,?_⟩
  rw [show level t = fun z => increase 0 t 0 z - increase t 0 0 z from rfl,
    integral_sub h1 h2,e1,e2,← mul_sub,duration,duration,sub_zero,zero_sub]
  congr 1
  rcases le_total 0 t with ht|ht
  · rw [Real.coe_toNNReal _ ht,Real.toNNReal_of_nonpos (neg_nonpos.mpr ht),NNReal.coe_zero,
      sub_zero]
  · rw [Real.toNNReal_of_nonpos ht,NNReal.coe_zero,Real.coe_toNNReal _ (neg_nonneg.mpr ht),
      zero_sub,neg_neg]

theorem spatial_mean (hπ : StationarySlopes π) (a : ℝ) (x : ℤ) :
    Integrable (fun z => (pin (state a z) x : ℝ)) (joint hπ) ∧
      (∫ z, (pin (state a z) x : ℝ) ∂joint hπ) = 0 := by
  obtain ⟨hi,he⟩ := centered_pin hπ.integrable hπ.centered x
  have hp := state_law hπ a
  have hm : Measurable (fun y => (pin y x : ℝ)) :=
    (continuous_coordinate x).measurable.comp continuous_pin.measurable
  constructor
  · simpa only [Function.comp_def] using hp.integrable_comp_of_integrable hi
  · simpa only [Function.comp_def] using (integral_preserving hp hm).trans he

theorem H_centered (hπ : StationarySlopes π) (t : ℝ) (x : ℤ) :
    Integrable (H t x) (joint hπ) ∧ (∫ z, H t x z ∂joint hπ) = 0 := by
  obtain ⟨h1,e1⟩ := level_mean hπ t
  obtain ⟨h2,e2⟩ := spatial_mean hπ t x
  refine ⟨(h1.add h2).sub (integrable_const _),?_⟩
  rw [show H t x = fun z => level t z + pin (state t z) x - speed*t from rfl,
    integral_sub (f := fun z => level t z + (pin (state t z) x : ℝ))
      (h1.add h2) (integrable_const _), integral_add h1 h2,e1,e2,
    integral_const,probReal_univ,one_smul,add_zero,sub_self]

theorem increment_centered (hπ : StationarySlopes π) (a b : ℝ) (x y : ℤ) :
    Integrable (fun z => H b y z - H a x z) (joint hπ) ∧
      (∫ z, H b y z - H a x z ∂joint hπ) = 0 := by
  obtain ⟨h1,e1⟩ := H_centered hπ b y
  obtain ⟨h2,e2⟩ := H_centered hπ a x
  exact ⟨h1.sub h2,by rw [integral_sub h1 h2,e1,e2,sub_zero]⟩

end
end KPZ.Intervals
