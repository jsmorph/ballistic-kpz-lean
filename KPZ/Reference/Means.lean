module

public import KPZ.Reference.Adjoint

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Response (walk)

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {μ : Measure Ω} {ν : Measure Λ} {f g : Ω → ℝ} {u v : ℝ}

def HasMean (μ : Measure Ω) (f : Ω → ℝ) (u : ℝ) :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = u

theorem HasMean.const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) :
    HasMean μ (fun _ => c) c := ⟨integrable_const _,by simp⟩

theorem HasMean.comp (h : HasMean μ f u) {X : Λ → Ω} (hX : MeasurePreserving X ν μ) :
    HasMean ν (fun x => f (X x)) u := by
  refine ⟨hX.integrable_comp_of_integrable h.1,?_⟩
  have he := integral_map hX.measurable.aemeasurable
    (show AEStronglyMeasurable f (ν.map X) from hX.map_eq.symm ▸ h.1.aestronglyMeasurable)
  rw [hX.map_eq] at he
  exact he.symm.trans h.2

theorem HasMean.add (hf : HasMean μ f u) (hg : HasMean μ g v) :
    HasMean μ (fun w => f w + g w) (u+v) :=
  ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

theorem HasMean.sub (hf : HasMean μ f u) (hg : HasMean μ g v) :
    HasMean μ (fun w => f w - g w) (u-v) :=
  ⟨hf.1.sub hg.1,by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩

theorem HasMean.mul (hf : HasMean μ f u) (c : ℝ) :
    HasMean μ (fun w => c * f w) (c*u) :=
  ⟨hf.1.const_mul _,by rw [integral_const_mul,hf.2]⟩

theorem HasMean.congr (hf : HasMean μ f u) (h : ∀ w, f w = g w) (he : u = v) :
    HasMean μ g v := funext h ▸ he ▸ hf

theorem HasMean.sum {ι : Type*} {X : ι → Ω → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, HasMean μ (X i) u) :
    HasMean μ (fun w => ∑ i ∈ s, X i w) (s.card*u) := by
  have hi := fun i hi => (h i hi).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact (Finset.sum_congr rfl (fun i hi => (h i hi).2)).trans (by simp)

def slope (a : Rate) : ℝ := 1/(1-a.val) - 1/a.val

theorem left_mean (a : Rate) : HasMean (leftLaw a) id (1/(1-a.val)) :=
  integrable_and_integral_id_expMeasure (sub_pos.mpr a.property.2)

theorem right_mean (a : Rate) : HasMean (rightLaw a) id (1/a.val) :=
  integrable_and_integral_id_expMeasure a.property.1

theorem step_mean (a : Rate) : HasMean (stepLaw a) id (slope a) := by
  have hl := (left_mean a).comp (measurePreserving_fst (ν := rightLaw a))
  have hr := (right_mean a).comp (measurePreserving_snd (μ := leftLaw a))
  refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable
    measurable_difference.aemeasurable).mpr (hl.sub hr).1,?_⟩
  rw [stepLaw,integral_map measurable_difference.aemeasurable measurable_id.aestronglyMeasurable]
  exact (hl.sub hr).2

theorem walk_mean (a : Rate) (i : ℤ) :
    HasMean (iid (stepLaw a)) (walk i) (i*slope a) := by
  have hm (j : ℤ) := (step_mean a).comp (measurePreserving_eval_infinitePi
    (fun _ : ℤ => stepLaw a) j)
  have hs (s : Finset ℤ) := HasMean.sum s (X := fun j (x : Row) => x j) (fun j _ => hm j)
  apply ((hs (Finset.Ioc 0 i)).sub (hs (Finset.Ioc i 0))).congr (fun _ => rfl)
  rw [← sub_mul,Int.card_Ioc,Int.card_Ioc,sub_zero,zero_sub]
  have he : (i.toNat:ℤ) - (-i).toNat = i := by omega
  congr 1
  exact_mod_cast he

end
end KPZ.Reference
