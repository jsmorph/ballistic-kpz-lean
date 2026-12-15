module

public import KPZ.FlatProfile.Intrinsic

@[expose] public section

namespace KPZ.FlatProfile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Profiles Calibration Fields Interpolation Intrinsic Intervals Geodesics KPZDirectedLandscape
noncomputable section

variable {n m : ℕ} {w α R δ : ℝ} {η : Timeline} {P : FieldLaw}
  {W A : ℕ → ℝ} {k : ℕ → ℕ}

variable {w' α' : ℝ} {W' A' : ℕ → ℝ}

def fieldDilation (a b : ℝ) (F : Passage) : Passage :=
  ⟨fun z => a * F ⟨(b*z.1.1,z.1.2.1,b*z.1.2.2.1,z.1.2.2.2),z.property⟩,by fun_prop⟩

@[fun_prop] theorem continuous_fieldDilation :
    Continuous (fun p : (ℝ × ℝ) × Passage => fieldDilation p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ((ℝ × ℝ) × Passage) × R4up => p.1.1.1 * p.1.2
    ⟨(p.1.1.2*p.2.1.1,p.2.1.2.1,p.1.1.2*p.2.1.2.2.1,p.2.1.2.2.2),p.2.property⟩)
  fun_prop

@[simp] theorem fieldDilation_one : fieldDilation 1 1 = id := by
  ext F z
  simp [fieldDilation]

private theorem line_mul (x r : ℝ) (f : ℤ → ℝ) :
    r * line x f = line x (fun i => r*f i) := by
  unfold line
  simp only [smul_eq_mul]
  ring

private theorem rectangle_mul (z : Quad) (r : ℝ) (f : Vertex → ℝ) :
    r * rectangle z f = rectangle z (fun i => r*f i) := by
  simp only [rectangle,line_mul]

theorem dilation_layer (hw : 0 < w) (hα : 0 < α) (η : Timeline) :
    fieldDilation (α/α') (w'/w) (Spatial.layer n w α η) =
      Spatial.layer n w' α' η := by
  ext z
  simp only [fieldDilation,ContinuousMap.coe_mk,Spatial.layer,Function.comp_apply,
    Laws.reverseField,Laws.invert,ContinuousMap.comp_apply,Intrinsic.field,
    rectangle_apply,rectangle_mul]
  congr 1
  · ext <;> simp only [Interpolation.scale] <;> field_simp
  funext i
  simp only [Intrinsic.value,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  field_simp

theorem dilation_layerLaw (hw : 0 < w) (hα : 0 < α) :
    (Spatial.layerLaw n w α).map (fieldDilation (α/α') (w'/w)) =
      Spatial.layerLaw n w' α' := by
  have h : Continuous (fieldDilation (α/α') (w'/w)) :=
    continuous_fieldDilation.comp
      ((continuous_const (y := (α/α',w'/w))).prodMk continuous_id)
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,← (Spatial.layer_law _ _ _).map_eq,
    ← (Spatial.layer_law _ _ _).map_eq,
    Measure.map_map h.measurable (Spatial.layer_law _ _ _).measurable]
  exact congrArg (fun f => process.map f) (funext (dilation_layer hw hα))

theorem layers {B : ℝ} (hs : Scales W A B) (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun j => Spatial.layerLaw (k j) (W (k j)) (A (k j))) atTop (𝓝 P))
    (ha : Tendsto (fun n => A n / A' n) atTop (𝓝 1))
    (hw : Tendsto (fun n => W' n / W n) atTop (𝓝 1)) :
    Tendsto (fun j => Spatial.layerLaw (k j) (W' (k j)) (A' (k j))) atTop (𝓝 P) := by
  let := TopologicalSpace.metrizableSpaceMetric Passage
  let f : C((ℝ × ℝ) × Passage,Passage) :=
    ⟨fun p => fieldDilation p.1.1 p.1.2 p.2,continuous_fieldDilation⟩
  have ht := Laws.vary hp f ((ha.prodMk_nhds hw).comp hk)
  have hid : P.map (fun F => f ((1,1),F)) = P := by
    change P.map (fieldDilation 1 1) = P
    rw [fieldDilation_one]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [hid] at ht
  refine ht.congr' ?_
  filter_upwards [hk.eventually hs.eventually] with j hj
  exact dilation_layerLaw hj.1.width hj.1.amplitude

private theorem compare (x y : ℕ → ℝ)
    (h : Tendsto (fun n => y n / x n) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, 0 < x n → 0 < y n ∧ x n ≤ 2*y n ∧ y n ≤ 2*x n := by
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    h.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with n hl hu
  intro hx
  have he := (lt_div_iff₀ hx).mp hl
  exact ⟨by linarith,by linarith,((div_lt_iff₀ hx).mp hu).le⟩

theorem compare_scales {B : ℝ} (hs : Scales W A B)
    (ha : Tendsto (fun n => A n / A' n) atTop (𝓝 1))
    (hw : Tendsto (fun n => W' n / W n) atTop (𝓝 1)) :
    Scales W' A' (2*B) := by
  have h : Tendsto (fun n => A' n / A n) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using ha.inv₀ one_ne_zero
  have hB := zero_le_one.trans hs.factor
  refine ⟨by linarith [hs.factor],?_⟩
  filter_upwards [hs.eventually,compare W W' hw,compare A A' h] with n hs hw ha
  obtain ⟨hw',hw₁,hw₂⟩ := hw hs.1.width
  obtain ⟨ha',ha₁,_⟩ := ha hs.1.amplitude
  refine ⟨⟨hs.1.time,hw',ha',?_,?_⟩,?_⟩
  · rw [mul_assoc]
    exact hw₂.trans (mul_le_mul_of_nonneg_left hs.1.upper (by norm_num))
  · rw [mul_comm (2:ℝ),mul_assoc]
    exact hs.1.lower.trans (mul_le_mul_of_nonneg_left ha₁ hB)
  rw [mul_comm (2:ℝ),mul_assoc]
  exact hs.2.trans (mul_le_mul_of_nonneg_left hw₁ hB)

end

end KPZ.FlatProfile
