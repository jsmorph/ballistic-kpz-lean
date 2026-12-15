module

public import KPZ.Drift.Zoom

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}
open Intrinsic
variable {F : Passage} {s t : ℝ}

open Interpolation Intervals Calibration Fields Geodesics

private theorem line_mul (x r : ℝ) (f : ℤ → ℝ) :
    r * line x f = line x (fun i => r*f i) := by
  unfold line
  simp only [smul_eq_mul]
  ring

private theorem rectangle_mul (z : Quad) (r : ℝ) (f : Vertex → ℝ) :
    r * rectangle z f = rectangle z (fun i => r*f i) := by
  simp only [rectangle,line_mul]

theorem zoom_field (V : ℝ≥0) (n : ℕ) (a b : ℝ) (ω : Timeline) :
    zoomField V (Intrinsic.field n a b ω) =
      Intrinsic.field n (ell V*a) (ell V^2*b) ω := by
  ext z
  simp only [zoomField,ContinuousMap.coe_mk,Intrinsic.field,rectangle_apply,rectangle_mul]
  congr 1
  · ext <;> simp only [Interpolation.scale] <;> ring
  funext i
  simp only [Intrinsic.value,Pi.smul_apply,smul_eq_mul,mul_inv_rev]
  ring

theorem zoom_law (V : ℝ≥0) (n : ℕ) (a b : ℝ) :
    zoomFieldLaw V (law n a b) = law n (ell V*a) (ell V^2*b) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [← (zoomField_map _ _).map_eq,law_eq,law_eq,Measure.map_map
    (continuous_zoomField _).measurable (measurable_field _ _ _)]
  congr 1
  exact funext (zoom_field _ _ _ _)

theorem zoom_kernel (hl : Converges ρ κ A₀ W₀ σ ν) (V : ℝ≥0) :
    Tendsto (fun j => law (κ j) (ell V*spatialWidth (κ j)) (ell V^2*beta (κ j)))
      atTop (𝓝 (zoomFieldLaw V ν)) := by
  simp_rw [← zoom_law]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl.kernel
    (continuous_zoomField V)

theorem zoom_scales (hV : 0 < V) :
    ∃ B : ℝ, Scales (fun n => ell V*spatialWidth n) (fun n => ell V^2*beta n) B ∧
      ∀ᶠ n : ℕ in atTop, ell V^2*beta n ≤ B*beta n := by
  have h := ell_pos hV
  obtain ⟨B,h₁,h₂,h₃,h₄,h₅⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (ell V)).and ((eventually_ge_atTop (ell V^2)).and
      ((eventually_ge_atTop (1/ell V)).and (eventually_ge_atTop (1/ell V^2)))))).exists
  rw [div_le_iff₀ h] at h₄
  rw [div_le_iff₀ (by positivity)] at h₅
  refine ⟨B,⟨h₁,?_⟩,Eventually.of_forall fun n => mul_le_mul_of_nonneg_right h₃ (beta_pos n).le⟩
  filter_upwards [Geodesics.pressure.eventually] with n hn
  have hw := hn.1.width
  have ha := hn.1.amplitude
  refine ⟨⟨hn.1.time,mul_pos h hw,mul_pos (sq_pos_of_pos h) ha,
    mul_le_mul_of_nonneg_right h₂ hw.le,?_⟩,?_⟩
  · rw [← mul_assoc]
    exact le_mul_of_one_le_left ha.le h₅
  rw [← mul_assoc]
  exact le_mul_of_one_le_left hw.le h₄

theorem zoom_limit (hl : Converges ρ κ A₀ W₀ σ ν) (hV : 0 < V) :
    Laws.Limit (zoomFieldLaw V ν) := by
  obtain ⟨B,hB,_⟩ := zoom_scales hV
  exact Laws.limit hB hl.large (zoom_kernel hl V)

theorem zoom_coercivity (hl : Converges ρ κ A₀ W₀ σ ν) (hV : 0 < V) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ F ∂(zoomFieldLaw V ν : Measure Passage), Free.Coercive η F := by
  obtain ⟨B,hB,hb⟩ := zoom_scales hV
  exact ((Laws.comparable hB hb).limits hl.large (zoom_kernel hl V)).2.growth

end
end KPZ.Drift
