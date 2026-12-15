module

public import KPZ.Spatial.Finite
public import KPZ.Spatial.Output
public import KPZ.Drift.ZoomTheorem

@[expose] public section

namespace KPZ.Spatial

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open Drift Intrinsic
variable {σ : LineLaw} {ν : FieldLaw} {τ : Time} {ι : Type} [Fintype ι]
open Calibration Fields Geodesics
variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ} {A₀ W₀ : Curve} {V : ℝ≥0}

theorem sizes (hl : Converges ρ κ A₀ W₀ σ ν) (hc : Canonical A₀ W₀) (hV : 0 < V) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ τ : Time, ∀ᶠ j in atTop,
      Size (ell V*spatialWidth (κ j)) K τ (steps (κ j) τ) := by
  obtain ⟨c,C,hc,_,h⟩ := hc
  have he := ell_pos hV
  let K := max 1 (max (2*ell V/c) (2*C/ell V))
  have hK : 1 ≤ K := le_max_left _ _
  have hK' := zero_lt_one.trans_le hK
  have h₁ : 2*ell V ≤ K*c := (div_le_iff₀ hc).mp
    (le_max_of_le_right (le_max_left _ _))
  have h₂ : 2*C ≤ K*ell V := (div_le_iff₀ he).mp
    (le_max_of_le_right (le_max_right _ _))
  refine ⟨K,hK,fun τ => ?_⟩
  have h₃ : c*canonicalWidth τ ≤ W₀ τ := (h τ).2.2.1
  have h₄ : W₀ τ ≤ C*canonicalWidth τ := (h τ).2.2.2
  have ht := (spatialWidth_tendsto beta_growth).comp
    (tendsto_natCast_atTop_atTop.comp (hl.steps_large τ))
  filter_upwards [hl.step_width τ,ht.eventually_ge_atTop 4] with j hj hs
  have hw := zero_lt_one.trans_le hj.1
  have hr := mul_pos (canonicalWidth_pos τ) hw
  refine ⟨mul_pos he hw,hK,?_,?_,hs⟩
  · linarith only [mul_le_mul_of_nonneg_right h₁ hr.le,
      mul_le_mul_of_nonneg_right h₃ (mul_pos hK' hw).le,
      mul_le_mul_of_nonneg_left hj.2.1 hK'.le]
  · linarith only [mul_le_mul_of_nonneg_right h₂ hr.le,
      mul_le_mul_of_nonneg_right h₄ hw.le,hj.2.2]

theorem layer_limit (hl : Converges ρ κ A₀ W₀ σ ν) (hV : 0 < V) :
    Tendsto (fun j => layerLaw (κ j) (ell V*spatialWidth (κ j)) (ell V^2*beta (κ j)))
      atTop (𝓝 (zoomFieldLaw V ν)) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (zoom_kernel hl V) continuous_reverseField
  have he : (zoomFieldLaw V ν).map Laws.reverseField = zoomFieldLaw V ν :=
    ProbabilityMeasure.toMeasure_injective (zoom_limit hl hV).reversal.map_eq
  rw [he] at ht
  exact ht

theorem kernel (hl : Converges ρ κ A₀ W₀ σ ν) (hc : Canonical A₀ W₀) (hV : 0 < V) :
    KernelBound (zoomFieldLaw V ν) := by
  obtain ⟨K,hK,hk⟩ := sizes hl hc hV
  intro A q hA hq
  have hd : 1 ≤ A*K+1 := le_add_of_nonneg_left (mul_nonneg
    (zero_le_one.trans hA) (zero_le_one.trans hK))
  obtain ⟨C,p,hC,hp,h⟩ := capture hd hq
  have h₀ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (show (1:ℝ) ≤ 8 by norm_num) hK) hC
  refine ⟨8*K*C,p,h₀,hp,?_⟩
  intro τ u M R hu hM hR ι _ a b hab hb hs
  have hu' := zero_lt_one.trans_le hu
  have hr : K*(C+1)*u^p ≤ R := by
    apply le_trans _ hR
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (show C+1 ≤ 8*C by linarith)
      (zero_le_one.trans hK)]
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ≥0)).comp (hl.steps_large τ)
  apply kernel_limit (layer_limit hl hV) (hl.stepTime_limit τ)
  filter_upwards [hl.positive,(hl.steps_large τ).eventually_gt_atTop 0,hk τ,
    ht.eventually (h u hu)] with j hj hj' hk' hn
  exact finite hj hj' hk' hA hq hC hp hu hM hr hab hb hs hn _

/-- Spatial localization and independent local copies for the normalized evolution. -/
theorem output (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) :
    OutputBound (zoomLineLaw V σ) (zoomFieldLaw V ν) :=
  (kernel hl (TiltLaw.quadratic hρ hl h hV).2.2.2 hV).output (zoom_bounds hρ hl h hV)

end
end KPZ.Spatial
