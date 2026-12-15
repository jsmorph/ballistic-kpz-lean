module

public import KPZ.Drift.Flat
public import Mathlib.Probability.Process.FiniteDimensionalLaws

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {ι X : Type} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {u : X → ι → ℝ}

def phase (x : ℝ) := Complex.exp (x*Complex.I)

@[fun_prop] theorem continuous_phase : Continuous phase := by unfold phase; fun_prop

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem integrable_phase {g : X → ℝ} (hg : Measurable g) : Integrable (phase ∘ g) μ :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => (norm_phase _).le)

theorem phase_sum (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

omit [IsFiniteMeasure μ] in
theorem dual_test (hu : Measurable u) (s : Finset ι) (L : StrongDual ℝ (s → ℝ)) :
    charFunDual (μ.map (fun x => s.restrict (u x))) L =
      ∫ x, phase (L (s.restrict (u x))) ∂μ := by
  have hm : Measurable (fun x => s.restrict (u x)) := (Finset.measurable_restrict s).comp hu
  rw [charFunDual_apply,integral_map hm.aemeasurable (by fun_prop)]
  rfl

theorem determine (hu : MeasurableEmbedding u)
    (h : ∀ (s : Finset ι) (L : StrongDual ℝ (s → ℝ)),
      (∫ x, phase (L (s.restrict (u x))) ∂μ) = ∫ x, phase (L (s.restrict (u x))) ∂ν) :
    μ = ν := by
  apply hu.map_injective
  have hh : ∀ s : Finset ι, μ.map (fun x => s.restrict (u x)) =
      ν.map (fun x => s.restrict (u x)) := by
    intro s
    apply Measure.ext_of_charFunDual
    funext L
    rw [dual_test hu.measurable,dual_test hu.measurable,h]
  have hm := isProjectiveLimit_map (X := fun i x => u x i) (P := μ) hu.measurable.aemeasurable
  simp_rw [hh] at hm
  exact hm.unique (isProjectiveLimit_map (X := fun i x => u x i) (P := ν)
    hu.measurable.aemeasurable)

def readLine (f : Line) (q : ℚ) := f q

theorem readLine_embedding : MeasurableEmbedding readLine := by
  have hm : Measurable readLine := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  refine hm.measurableEmbedding fun f g he => ?_
  exact DFunLike.coe_injective
    (Rat.denseRange_cast.equalizer f.continuous g.continuous he)

end
end KPZ.Flat
