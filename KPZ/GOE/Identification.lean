module

public import KPZ.GOE.Tail
public import KPZ.GOE

@[expose] public section

namespace KPZ.GOE

open MeasureTheory Filter Topology Set RMTFoundations.AiryKernel RMTFoundations.TWLeftTail
noncomputable section

def MatrixLimit : Prop :=
  ∀ x : ℝ, Tendsto (fun m => (law m).real {ω | edge m ω ≤ x}) atTop (𝓝 (TW1R x))

theorem MatrixLimit.monotone (h : MatrixLimit) : Monotone TW1R := by
  intro x y hxy
  exact le_of_tendsto_of_tendsto' (h x) (h y) fun m =>
    measureReal_mono (fun _ h => le_trans h hxy)

def MatrixLimit.cumulative (h : MatrixLimit) : StieltjesFunction ℝ :=
  ⟨TW1R,h.monotone,fun _ => TW1R_continuous.continuousWithinAt⟩

def MatrixLimit.limit (h : MatrixLimit) : ProbabilityMeasure ℝ :=
  ⟨h.cumulative.measure,⟨by
    rw [StieltjesFunction.measure_univ _ TW1R_tendsto_atBot_zero_unconditional TW1R_tendsto_atTop_one]
    simp⟩⟩

theorem MatrixLimit.cdf (h : MatrixLimit) (x : ℝ) :
    (h.limit : Measure ℝ).real (Iic x) = TW1R x := by
  change h.cumulative.measure.real (Iic x) = _
  rw [Measure.real,StieltjesFunction.measure_Iic _ TW1R_tendsto_atBot_zero_unconditional,sub_zero]
  exact ENNReal.toReal_ofReal (TW1R_nonneg_unconditional x)

theorem weak_of_Iic {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : ∀ x, Tendsto (fun n => (μ n : Measure ℝ).real (Iic x))
      atTop (𝓝 ((ν : Measure ℝ).real (Iic x)))) : Tendsto μ atTop (𝓝 ν) := by
  apply (isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨a,b,_,rfl⟩
    exact measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
    obtain ⟨z,hz,hz'⟩ := exists_between hb
    exact ⟨Ioc a z,⟨a,z,ha.trans hz,rfl⟩,Ioc_mem_nhds ha hz,
      fun _ hy => hs ⟨hy.1,hy.2.trans_lt hz'⟩⟩
  rintro _ ⟨a,b,hab,rfl⟩
  change a < b at hab
  have he (ρ : ProbabilityMeasure ℝ) :
      (ρ (Ioc a b) : ℝ) = (ρ : Measure ℝ).real (Iic b) - (ρ : Measure ℝ).real (Iic a) := by
    change (ρ : Measure ℝ).real (Ioc a b) = _
    rw [← measureReal_sdiff (μ := (ρ : Measure ℝ)) (Iic_subset_Iic.mpr hab.le) measurableSet_Iic]
    congr 1
    ext x
    simp [and_comm]
  rw [← NNReal.tendsto_coe]
  simp only [id_eq,he]
  exact (h b).sub (h a)

theorem MatrixLimit.identify (h : MatrixLimit) : IsTracyWidomGOE h.limit := by
  refine ⟨fun n => (measurable_edge n).aemeasurable,measurable_id.aemeasurable,?_⟩
  apply weak_of_Iic
  intro x
  change Tendsto (fun n => ((law n).map (edge n)).real (Iic x)) atTop
    (𝓝 (((h.limit : Measure ℝ).map id).real (Iic x)))
  rw [Measure.map_id,h.cdf]
  simp only [Measure.real,Measure.map_apply (measurable_edge _) measurableSet_Iic]
  exact h x

theorem MatrixLimit.tail (h : MatrixLimit) : GOERightTail (h.limit : Measure ℝ) :=
  right_tail h.cdf

end
end KPZ.GOE
