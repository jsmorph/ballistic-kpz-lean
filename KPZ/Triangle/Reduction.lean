module

public import KPZ.Triangle.Integral
public import KPZ.GOE.Limit
public import KPZ.Reference.Law
public import KPZ.Encounter.Local

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal
noncomputable section

open Reference GOE Set

def threshold (m : ℕ) (s : ℝ) := 4*m + s * cubeScale (4*m)

def distribution (m : ℕ) (s : ℝ) :=
  ∫ x in region (2*m) (threshold m s), exp (-∑ p, x p)

theorem fluctuation_cdf {m : ℕ} (hm : 0 < m) (s : ℝ) :
    (field.map (Reference.fluctuation m)).real (Iic s) = distribution m s := by
  have h : Measurable (Reference.fluctuation m) := (Reference.measurable_flat m).div_const _
  rw [distribution,← flat_integral,Measure.real,Measure.map_apply h measurableSet_Iic]
  congr 2
  ext z
  change Reference.flat m z / cubeScale (4*m) ≤ s ↔
    Reference.flat m z + 4*m ≤ 4*m + s*cubeScale (4*m)
  rw [div_le_iff₀ (cubeScale_pos (by positivity)),add_comm (Reference.flat m z),
    add_le_add_iff_left]

def AiryLimit : Prop := ∀ s : ℝ,
  Tendsto (fun m => distribution m s) atTop (𝓝 (airyHankelCdf s))

theorem flat_limit (h : AiryLimit) : Reference.FlatLimit tracyWidom := by
  refine ⟨fun n => ((Reference.measurable_flat n).div_const _).aemeasurable,
    measurable_id.aemeasurable,?_⟩
  apply weak_of_Iic
  intro s
  change Tendsto (fun n => (field.map (Reference.fluctuation n)).real (Iic s)) atTop
    (𝓝 (((tracyWidom : Measure ℝ).map id).real (Iic s)))
  rw [Measure.map_id,tracyWidom_cdf]
  exact (h s).congr' ((eventually_gt_atTop 0).mono fun _ hn => (fluctuation_cdf hn s).symm)

theorem one_point (hm : Response.Coordinates.Shell.MeetingInput) (hf : AiryLimit) :
    FlatOnePointLaw :=
  Reference.one_point_of_flat matrix_limit (Encounter.local_exchange hm) (flat_limit hf)

end
end KPZ.Triangle
