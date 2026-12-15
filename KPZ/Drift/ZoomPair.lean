module

public import KPZ.Drift.Zoom
public import KPZ.TiltLaw.Current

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

theorem zoom_offer (V : ℝ≥0) (τ : Time) (w : Pair) (x y : ℝ) :
    offer τ (zoomPair V w) y x = (ell V^2)⁻¹ * offer τ w (ell V*y) (ell V*x) := by
  change zoom V w.1 x + fieldAt (zoomField V w.2) 0 τ.val τ.property x y = _
  rw [zoom_apply,zoom_fieldAt,← mul_add]
  rfl

theorem zoom_localized (hV : 0 < V) (h : localized τ w) :
    localized τ (zoomPair V w) := by
  have hℓ := ell_pos hV
  intro N
  obtain ⟨K,hK⟩ := exists_nat_ge (ell V*N)
  obtain ⟨m,hm⟩ := h.stable K
  obtain ⟨M,hM⟩ := exists_nat_ge ((m:ℝ)/ell V)
  refine ⟨M,fun n hn y hy => le_antisymm (restricted_le ?_) (restricted_mono hn _ _ _)⟩
  intro x _
  have hy' : |ell V*y| ≤ K := by
    rw [abs_mul,abs_of_pos hℓ]
    exact (mul_le_mul_of_nonneg_left hy hℓ.le).trans hK
  obtain ⟨z,hz,he⟩ := (restricted_max m τ w (ell V*y)).1
  have hi : |z/ell V| ≤ M := by
    rw [abs_div,abs_of_pos hℓ]
    exact (div_le_div_of_nonneg_right (abs_le.mpr hz) hℓ.le).trans hM
  refine le_trans ?_ (le_restricted _ _ _ hi)
  rw [zoom_offer,zoom_offer,mul_div_cancel₀ _ hℓ.ne',he,hm m le_rfl _ hy',← h.evolve_eq]
  exact mul_le_mul_of_nonneg_left ((h.maximizes _).2 (mem_range_self _)) (by positivity)

theorem zoom_evolve (hV : 0 < V) (h : localized τ w) :
    Profiles.evolve τ (zoomPair V w) = zoom V (Profiles.evolve τ w) := by
  have hℓ := ell_pos hV
  ext y
  rw [zoom_apply]
  have h₁ := (zoom_localized hV h).maximizes y
  have h₂ := h.maximizes (ell V*y)
  apply h₁.unique
  constructor
  · obtain ⟨x,hx⟩ := h₂.1
    exact ⟨x/ell V,by rw [zoom_offer,mul_div_cancel₀ _ hℓ.ne',hx]⟩
  rintro _ ⟨x,rfl⟩
  rw [zoom_offer]
  exact mul_le_mul_of_nonneg_left (h₂.2 (mem_range_self _)) (by positivity)

theorem zoom_addDrift (hV : 0 < V) (p : ℝ) (w : Pair) :
    addDrift (linearDrift p) (zoomPair V w) =
      zoomPair V (addDrift (linearDrift (ell V*p)) w) := by
  have hℓ := ell_pos hV
  refine Prod.ext ?_ rfl
  change zoom V w.1 + linearDrift p = zoom V (w.1 + linearDrift (ell V*p))
  ext x
  simp only [zoom_apply,ContinuousMap.add_apply,linearDrift_apply]
  field_simp

theorem zoom_gain (hV : 0 < V)
    (h : localized τ (addDrift (linearDrift (ell V*p)) w)) (y : ℝ) :
    gain τ (linearDrift p) y (zoomPair V w) =
      (ell V^2)⁻¹ * gain τ (linearDrift (ell V*p)) (ell V*y) w := by
  have hℓ := ell_pos hV
  simp only [gain,zoom_addDrift hV,zoom_evolve hV h,zoom_apply,linearDrift_apply]
  change _ - (zoom V w.1 y + _) = _
  rw [zoom_apply]
  field_simp

theorem zoom_advance (hV : 0 < V)
    (h : localized τ (addDrift (linearDrift (ell V*p)) w)) :
    TiltLaw.advance τ p (zoomPair V w) =
      zoom V (TiltLaw.advance τ (ell V*p) w) := by
  have hℓ := ell_pos hV
  ext x
  simp only [TiltLaw.advance,TiltLaw.output,ContinuousMap.sub_apply,update_eval,
    zoom_addDrift hV,zoom_evolve hV h,zoom_apply,linearDrift_apply,mul_zero]
  field_simp

theorem zoom_stationary (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (τ : Time) (p : ℝ) :
    MeasurePreserving (TiltLaw.advance τ p)
      ((zoomLineLaw V σ).prod (zoomFieldLaw V ν) : Measure Pair) (zoomLineLaw V σ) := by
  have h₁ := zoomPair_map V σ ν
  have h₂ := (zoom_map V σ).comp (TiltLaw.stationary hρ hl h hV τ (ell V*p))
  refine ⟨by fun_prop,?_⟩
  rw [← h₁.map_eq,Measure.map_map (TiltLaw.measurable_advance _ _) h₁.measurable,← h₂.map_eq]
  apply Measure.map_congr
  filter_upwards [optimized hρ hl] with w hw
  exact zoom_advance hV (hw τ _ (linearDrift_lipschitz (A := ‖ell V*p‖₊) (by simp)))

theorem zoom_current (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) :
    LinearCurrent (zoomLineLaw V σ) (zoomFieldLaw V ν) (fun p => p^2/4) := by
  have hℓ := ell_pos hV
  have h₁ := zoomPair_map V σ ν
  intro τ p
  rw [← h₁.map_eq,integral_map h₁.measurable.aemeasurable
    (measurable_gain _ _ _).aestronglyMeasurable]
  trans ∫ w, (ell V^2)⁻¹ * gain τ (linearDrift (ell V*p)) 0 w ∂(σ.prod ν : Measure Pair)
  · apply integral_congr_ae
    filter_upwards [optimized hρ hl] with w hw
    simpa only [mul_zero] using zoom_gain (p := p) hV
      (hw τ _ (linearDrift_lipschitz (A := ‖ell V*p‖₊) (by simp))) 0
  rw [integral_const_mul,(TiltLaw.quadratic hρ hl h hV).1]
  field_simp

end
end KPZ.Drift
