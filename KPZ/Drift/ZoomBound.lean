module

public import KPZ.Drift.ZoomEvents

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

def unzoom (V : ℝ≥0) (f : Line) : Line :=
  ⟨fun x => ell V^2*f (x/ell V),by fun_prop⟩

theorem unzoom_lipschitz (hV : 0 < V) (hf : LipschitzWith A f) :
    LipschitzWith (⟨ell V,(ell_pos hV).le⟩ * A) (unzoom V f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he := ell_pos hV
  have hb := hf.dist_le_mul (x/ell V) (y/ell V)
  simp only [Real.dist_eq,← sub_div,abs_div,abs_of_pos he] at hb
  simp only [Real.dist_eq,unzoom,ContinuousMap.coe_mk,← mul_sub,abs_mul,abs_of_pos (sq_pos_of_pos he)]
  change _ ≤ ell V*(A:ℝ)*|x-y|
  apply le_trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  exact le_of_eq (by field_simp)

theorem zoom_unzoom (hV : 0 < V) (f : Line) : zoom V (unzoom V f) = f := by
  have he := ell_pos hV
  ext x
  simp only [zoom_apply,unzoom,ContinuousMap.coe_mk,mul_div_cancel_left₀ _ he.ne',
    inv_mul_cancel_left₀ (by positivity : ell V^2 ≠ 0)]

theorem unzoom_addDrift (hV : 0 < V) (f : Line) (w : Pair) :
    addDrift f (zoomPair V w) = zoomPair V (addDrift (unzoom V f) w) := by
  refine Prod.ext ?_ rfl
  change zoom V w.1 + f = zoom V (w.1 + unzoom V f)
  ext x
  change zoom V w.1 x + f x = zoom V (w.1 + unzoom V f) x
  rw [show f x = zoom V (unzoom V f) x by rw [zoom_unzoom hV]]
  simp only [zoom_apply,ContinuousMap.add_apply,mul_add]

private theorem adjust (hC : 0 < C) (ha : 0 ≤ a)
    (hb : b ≤ K*a) (hL : 0 ≤ L) (hu : 1 ≤ u) (hD : L*C*K ≤ D)
    (hx : |x| ≤ C*u^p*b) : |L*x| ≤ D*u^p*a := by
  have hu' := zero_lt_one.trans_le hu
  rw [abs_mul,abs_of_nonneg hL]
  calc L*|x|
      _ ≤ L*(C*u^p*(K*a)) := mul_le_mul_of_nonneg_left
        (hx.trans (mul_le_mul_of_nonneg_left hb (by positivity))) hL
      _ = L*C*K*u^p*a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hD (by positivity)) ha

theorem Bound.zoom (hV : 0 < V) (hC : 0 < C) (hu : 1 ≤ u)
    (ha : A₀ τ ≤ K*canonicalHeight τ) (hb : W₀ τ ≤ K*canonicalWidth τ)
    (hD : max ((ell V^2)⁻¹*C*K) ((ell V)⁻¹*C*K) ≤ D)
    (h : Bound A₀ W₀ C p τ u w (ell V*y)) :
    Bound canonicalHeight canonicalWidth D p τ u (zoomPair V w) y := by
  have he := ell_pos hV
  have hd := (max_le_iff.mp hD).1
  refine ⟨zoom_localized hV h.stable,?_,fun x hx => ?_,?_⟩
  · rw [zoom_evolve hV h.stable]
    change |Drift.zoom V _ y - Drift.zoom V w.1 y| ≤ _
    rw [zoom_apply,zoom_apply,← mul_sub]
    exact adjust hC (canonicalHeight_pos τ).le ha (by positivity) hu hd h.change
  · rw [zoom_offer,zoom_offer] at hx
    have hi := h.distance (ell V*x) (le_of_mul_le_mul_left hx (by positivity))
    have hr := adjust hC (canonicalWidth_pos τ).le hb (by positivity) hu
      (max_le_iff.mp hD).2 hi
    rwa [← mul_sub,inv_mul_cancel_left₀ he.ne'] at hr
  rw [zoom_offer]
  change |_ - Drift.zoom V w.1 y| ≤ _
  rw [zoom_apply,← mul_sub]
  exact adjust hC (canonicalHeight_pos τ).le ha (by positivity) hu hd h.vertical

end
end KPZ.Drift
