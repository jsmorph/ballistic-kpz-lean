module

public import KPZ.Penalty.Law
public import KPZ.SingleRing

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section

theorem bits_independent (t : ℝ≥0) : iIndepFun (fun x ω => bits ω x) (clocks t) := by
  have h := clocks_iIndep (fun x : ℤ => {x}) (fun _ _ he => Finset.disjoint_singleton.mpr he) t
  exact h.comp (fun _ r => !r.isEmpty) (fun _ => .of_discrete)

theorem layer_independent (Λ : ℕ) : iIndepFun (fun x (z : Layer) => z x) (layer Λ) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  have h (i : ℤ) (hi : i ∈ S) : MeasurableSet ((fun z : Layer => z i) ⁻¹' A i) :=
    (hA i hi).preimage (measurable_pi_apply i)
  have hm : MeasurableSet (⋂ i ∈ S, (fun z : Layer => z i) ⁻¹' A i) :=
    MeasurableSet.biInter S.countable_toSet h
  rw [← (bits_layer Λ).measure_preimage hm.nullMeasurableSet,
    Set.preimage_iInter]
  simp only [Set.preimage_iInter,Set.preimage_preimage]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp (bits_independent _) S hA]
  exact Finset.prod_congr rfl fun i hi =>
    (bits_layer Λ).measure_preimage (h i hi).nullMeasurableSet

theorem layer_zero (Λ : ℕ) (x : ℤ) :
    (layer Λ).real {z | z x = false} = exp (-(tau Λ : ℝ)) := by
  have hm : MeasurableSet {z : Layer | z x = false} :=
    (measurableSet_singleton _).preimage (measurable_pi_apply x)
  have he : bits ⁻¹' {z : Layer | z x = false} = (fun ω : Slice => ω {x}) ⁻¹' {[]} := by
    ext; simp [bits]
  rw [← (bits_layer Λ).measureReal_preimage hm.nullMeasurableSet,he,
    (clocks_in _ _).measureReal_preimage (measurableSet_singleton _).nullMeasurableSet,
    Measure.real,history_atom _ (by simp)]
  simp [weight,exp_nonneg]

theorem layer_one (Λ : ℕ) (x : ℤ) :
    (layer Λ).real {z | z x = true} = 1 - exp (-(tau Λ : ℝ)) := by
  have hm : MeasurableSet {z : Layer | z x = false} :=
    (measurableSet_singleton _).preimage (measurable_pi_apply x)
  rw [← layer_zero Λ x, ← probReal_compl_eq_one_sub hm]
  congr 1
  ext z
  simp

theorem blocks_independent (Λ n : ℕ) : iIndepFun (fun i (z : Block n) => z i) (law Λ n) :=
  iIndepFun_pi (μ := fun _ => layer Λ) (X := fun _ => id) (fun _ => aemeasurable_id)

end
end KPZ.Penalty
