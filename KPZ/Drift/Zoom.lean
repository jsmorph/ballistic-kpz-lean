module

public import KPZ.Drift.Parabola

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

def ell (V : ℝ≥0) : ℝ := cubeScale (V/2)

theorem ell_pos (hV : 0 < V) : 0 < ell V := cubeScale_pos (by positivity)

theorem ell_cube (V : ℝ≥0) : ell V ^ 3 = (V:ℝ)/2 := by
  rw [ell,cubeScale_cube]
  push_cast
  rfl

def zoom (V : ℝ≥0) (f : Line) : Line :=
  ⟨fun x => (ell V ^ 2)⁻¹ * f (ell V * x),by fun_prop⟩

def zoomField (V : ℝ≥0) (F : Passage) : Passage :=
  ⟨fun z => (ell V ^ 2)⁻¹ * F
    ⟨(ell V*z.1.1,z.1.2.1,ell V*z.1.2.2.1,z.1.2.2.2),z.property⟩,by fun_prop⟩

theorem zoom_apply (V : ℝ≥0) (f : Line) (x : ℝ) :
    zoom V f x = (ell V ^ 2)⁻¹ * f (ell V * x) := rfl

theorem zoom_fieldAt (V : ℝ≥0) (F : Passage) (hst : s < t) (x y : ℝ) :
    fieldAt (zoomField V F) s t hst x y =
      (ell V ^ 2)⁻¹ * fieldAt F s t hst (ell V*x) (ell V*y) := rfl

@[fun_prop] theorem continuous_zoom (V : ℝ≥0) : Continuous (zoom V) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Line × ℝ => (ell V ^ 2)⁻¹ * z.1 (ell V*z.2))
  fun_prop

@[fun_prop] theorem continuous_zoomField (V : ℝ≥0) : Continuous (zoomField V) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Passage × R4up => (ell V ^ 2)⁻¹ * z.1
    ⟨(ell V*z.2.1.1,z.2.1.2.1,ell V*z.2.1.2.2.1,z.2.1.2.2.2),z.2.property⟩)
  fun_prop

def zoomPair (V : ℝ≥0) := Prod.map (zoom V) (zoomField V)

def zoomLineLaw (V : ℝ≥0) (σ : LineLaw) := σ.map (zoom V)

def zoomFieldLaw (V : ℝ≥0) (ν : FieldLaw) := ν.map (zoomField V)

theorem zoom_map (V : ℝ≥0) (σ : LineLaw) :
    MeasurePreserving (zoom V) (σ : Measure Line) (zoomLineLaw V σ) :=
  ⟨by fun_prop,by rw [zoomLineLaw,ProbabilityMeasure.toMeasure_map]⟩

theorem zoomField_map (V : ℝ≥0) (ν : FieldLaw) :
    MeasurePreserving (zoomField V) (ν : Measure Passage) (zoomFieldLaw V ν) :=
  ⟨by fun_prop,by rw [zoomFieldLaw,ProbabilityMeasure.toMeasure_map]⟩

theorem zoomPair_map (V : ℝ≥0) (σ : LineLaw) (ν : FieldLaw) :
    MeasurePreserving (zoomPair V) (σ.prod ν : Measure Pair)
      ((zoomLineLaw V σ).prod (zoomFieldLaw V ν)) :=
  (zoom_map _ _).prod (zoomField_map _ _)

theorem zoom_brownian (h : Brownian.Law σ V) (hV : 0 < V) :
    Brownian.Law (zoomLineLaw V σ) 2 := by
  have hR := ell_pos hV
  have hm := (continuous_zoom V).measurable
  constructor
  · constructor
    intro I
    have hI : Measurable (fun f : Line => I.restrict fun x => f x) :=
      Measurable.of_eval fun i => (continuous_eval_const (F := Line) i.val).measurable
    refine ⟨hI.aemeasurable,?_⟩
    rw [← (zoom_map V σ).map_eq,Measure.map_map hI hm]
    exact (((h.gaussian.comp_right (fun x : ℝ => ell V*x)).smul
      (fun _ => (ell V ^ 2)⁻¹)).hasGaussianLaw I).isGaussian_map
  · intro x
    rw [← (zoom_map V σ).map_eq,integral_map hm.aemeasurable (continuous_eval_const x).aestronglyMeasurable]
    simp only [zoom_apply,integral_const_mul,h.centered,mul_zero]
  · intro x y
    rw [← (zoom_map V σ).map_eq,covariance_map
      (continuous_eval_const x).aestronglyMeasurable (continuous_eval_const y).aestronglyMeasurable hm.aemeasurable]
    simp only [Function.comp_def,zoom_apply,covariance_const_mul_left,
      covariance_const_mul_right,h.cov,← mul_sub,abs_mul,abs_of_pos hR,← ell_cube V]
    push_cast
    field_simp

end
end KPZ.Drift
