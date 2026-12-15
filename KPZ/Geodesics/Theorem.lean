module

public import KPZ.Geodesics.Partition

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Intrinsic Intervals Comparison.Endpoint

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {P : ℕ → Timeline → Prop} {ε : ℝ}
open Fields Calibration

structure Geometry (F : Passage) : Prop where
  planar : Monge F
  composition : ∀ s u t : ℝ, ∀ hs : s < u, ∀ ht : u < t, ∀ x y : ℝ,
    IsGreatest (range fun z => fieldAt F s u hs x z + fieldAt F u t ht z y)
      (fieldAt F s t (hs.trans ht) x y)
  paths : ∀ s t : ℝ, s < t → ∀ x y : ℝ, ∃ γ, Geodesic F s t x y γ

theorem geometry (hc : CenteredTail) {B : ℝ} (h : Scales W A B)
    (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    ∀ᵐ F ∂(ν : Measure Passage), Geometry F := by
  have hh : Hypotheses := ⟨angular_contraction,hc,beta_growth,superlinear_loss⟩
  filter_upwards [supported hh h hk hf] with F hs
  exact ⟨hs.monge h.factor,fun _ _ _ => hs.composition h.factor,
    fun _ _ => hs.geodesic h.factor⟩

theorem composition_of_geometry (h : ∀ᵐ F ∂(ν : Measure Passage), Geometry F) :
    metric_composition ν := by
  filter_upwards [h] with F hs s u t x y h₁ h₂
  exact (hs.composition s u t h₁ h₂ x y).isLUB

/-- The simultaneous geometry assertions of Theorem 19.4. -/
theorem pressure_geometry (hc : CenteredTail) (hk : StrictMono k)
    (hf : Tendsto (fun j => law (k j) (spatialWidth (k j)) (beta (k j))) atTop (𝓝 ν)) :
    ∀ᵐ F ∂(ν : Measure Passage), Geometry F :=
  geometry hc pressure hk.tendsto_atTop hf

theorem pressure_composition (hc : CenteredTail) (hk : StrictMono k)
    (hf : Tendsto (fun j => law (k j) (spatialWidth (k j)) (beta (k j))) atTop (𝓝 ν)) :
    metric_composition ν :=
  composition_of_geometry (pressure_geometry hc hk hf)

end
end KPZ.Geodesics
