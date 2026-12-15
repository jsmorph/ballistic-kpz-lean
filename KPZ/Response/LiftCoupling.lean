module

public import KPZ.Response.CouplingCompact
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

namespace Transport

variable {X P : Type} [MeasurableSpace X] [MeasurableSpace P]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def fiber (μ : Measure X) (f : X → P) (a : P) : Measure X :=
  if μ (f ⁻¹' {a}) = 0 then μ else cond μ (f ⁻¹' {a})

instance (f : X → P) (a : P) : IsProbabilityMeasure (fiber μ f a) := by
  unfold fiber
  split
  · infer_instance
  · exact cond_isProbabilityMeasure ‹_›

variable [Fintype P] [DiscreteMeasurableSpace P] {f : X → P}

theorem mixture (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f) (A : Set X) :
    ∑ i, μ (f ⁻¹' {i}) * fiber μ f i A = μ A := by
  have h := congrArg (fun m : Measure X => m A) (sum_meas_smul_cond_fiber hf μ)
  simp only [sum_apply,smul_apply,smul_eq_mul] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  unfold fiber
  split <;> simp_all

omit [Fintype P] [IsProbabilityMeasure μ] in
theorem fiber_support (hf : Measurable f) {a : P} (ha : μ (f ⁻¹' {a}) ≠ 0) :
    ∀ᵐ x ∂fiber μ f a, f x = a := by
  rw [fiber,ite_eq_right ha]
  exact (Measure.smul_absolutelyContinuous (c := (μ (f ⁻¹' {a}))⁻¹)).ae_le
    (ae_restrict_mem (hf (.singleton a)))

def joint (μ ν : Measure X) (f : X → P) (w : P → P → ℝ≥0∞) :=
  ∑ i, ∑ j, w i j • (fiber μ f i).prod (fiber ν f j)

variable {w : P → P → ℝ≥0∞}

theorem joint_fst (hf : Measurable f) (hr : ∀ i, ∑ j, w i j = μ (f ⁻¹' {i})) :
    (joint μ ν f w).fst = μ := by
  ext A hA
  rw [Measure.fst_apply hA,← Set.prod_univ]
  simp only [joint,sum_apply,smul_apply,smul_eq_mul,Measure.prod_prod,
    measure_univ,mul_one,← Finset.sum_mul,hr]
  exact mixture μ hf A

theorem joint_snd (hf : Measurable f) (hc : ∀ j, ∑ i, w i j = ν (f ⁻¹' {j})) :
    (joint μ ν f w).snd = ν := by
  ext A hA
  rw [Measure.snd_apply hA,← Set.univ_prod]
  simp only [joint,sum_apply,smul_apply,smul_eq_mul,Measure.prod_prod,measure_univ,one_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,hc]
  exact mixture ν hf A

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem joint_support [LE P] (hf : Measurable f)
    (hr : ∀ i, ∑ j, w i j = μ (f ⁻¹' {i})) (hc : ∀ j, ∑ i, w i j = ν (f ⁻¹' {j}))
    (hs : ∀ i j, ¬ i ≤ j → w i j = 0) :
    ∀ᵐ z ∂joint μ ν f w, f z.1 ≤ f z.2 := by
  rw [ae_iff]
  simp only [joint,sum_apply,smul_apply,smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases h : w i j = 0
  · rw [h,zero_mul]
  have hi : μ (f ⁻¹' {i}) ≠ 0 := by
    rw [← hr]
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr h)
      (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j))).ne'
  have hj : ν (f ⁻¹' {j}) ≠ 0 := by
    rw [← hc]
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr h)
      (Finset.single_le_sum (f := fun l => w l j) (fun _ _ => bot_le) (Finset.mem_univ i))).ne'
  refine mul_eq_zero_of_right _ (ae_iff.mp ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (fiber_support hf hi),
    Measure.quasiMeasurePreserving_snd.ae (fiber_support hf hj)] with z hzi hzj
  rw [hzi,hzj]
  exact Classical.byContradiction fun hn => h (hs i j hn)

end Transport

end Response

end
end KPZ
