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

private theorem adjust_log (hℓ : 0 < L) (hc : 0 < c) (hr : 1 ≤ r)
    (hw : c*canonicalWidth τ ≤ W₀ τ) (x z : ℝ) :
    r + log (2 + |L*x-L*z| / W₀ τ) ≤
      (1 + log (max 1 (L/c))) * (r+log (2+|x-z|/canonicalWidth τ)) := by
  have hb := canonicalWidth_pos τ
  have hW := (mul_pos hc hb).trans_le hw
  have hu : 1 ≤ max 1 (L/c) := le_max_left _ _
  have hv := zero_lt_one.trans_le hu
  have hi : 2 + |L*x-L*z| / W₀ τ ≤ max 1 (L/c) * (2+|x-z|/canonicalWidth τ) := by
    rw [← mul_sub,abs_mul,abs_of_pos hℓ,mul_add]
    refine add_le_add (le_mul_of_one_le_left (by norm_num) hu) ?_
    calc L*|x-z|/W₀ τ
        _ ≤ L*|x-z|/(c*canonicalWidth τ) := div_le_div_of_nonneg_left (by positivity)
          (by positivity) hw
        _ = L/c*(|x-z|/canonicalWidth τ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hl := log_le_log (by positivity) hi
  rw [log_mul hv.ne' (by positivity)] at hl
  have hj : 1 ≤ r+log (2+|x-z|/canonicalWidth τ) :=
    le_add_of_le_of_nonneg hr (log_nonneg (by linarith [show 0 ≤ |x-z|/canonicalWidth τ by positivity]))
  linarith only [hl,le_mul_of_one_le_right (log_nonneg hu) hj]

private theorem shape_zoom (hV : 0 < V) (hc : 0 < c) (hC : 0 < C) (hK : 0 < K)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hw : c*canonicalWidth τ ≤ W₀ τ)
    (ha : A₀ τ ≤ K*canonicalHeight τ)
    (hL : (ell V^2)⁻¹ * C * (1 + log (max 1 (ell V/c)))^p * K ≤ L)
    (h : ShapeAt A₀ W₀ squareCost ε C p τ (ell V*z) r F) :
    ShapeAt canonicalHeight canonicalWidth squareCost ε L p τ z r (zoomField V F) := by
  intro x y u hu
  have ht : 0 < τ.val := τ.property
  have hℓ := ell_pos hV
  have hw' := (mul_pos hc (canonicalWidth_pos τ)).trans_le hw
  have hm := h (ell V*x) (ell V*y) (ell V*u)
    (hu.imp (congrArg (ell V*·)) (congrArg (ell V*·)))
  have he : τ.val*squareCost ((y-x)/τ.val) =
      (ell V^2)⁻¹ * (τ.val*squareCost ((ell V*y-ell V*x)/τ.val)) := by
    simp only [squareCost_apply]
    rw [← mul_sub]
    field_simp
  rw [zoom_fieldAt,he,← mul_add,abs_mul,abs_of_pos (by positivity : 0 < (ell V^2)⁻¹)]
  apply le_trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [mul_add,mul_left_comm _ ε]
  refine add_le_add le_rfl ?_
  let B := 1 + log (max 1 (ell V/c))
  let U := r+log (2+|u-z|/canonicalWidth τ)
  let X := r+log (2+|ell V*u-ell V*z| / W₀ τ)
  have hB : 0 ≤ B := add_nonneg zero_le_one (log_nonneg (le_max_left _ _))
  have hx : 0 ≤ X := add_nonneg (zero_le_one.trans hr)
    (log_nonneg (by linarith [show 0 ≤ |ell V*u-ell V*z| / W₀ τ by positivity]))
  have hu' : 0 ≤ U := by
    have hb := canonicalWidth_pos τ
    exact add_nonneg (zero_le_one.trans hr)
      (log_nonneg (by linarith [show 0 ≤ |u-z|/canonicalWidth τ by positivity]))
  have hp' : X^p ≤ B^p*U^p := by
    rw [← mul_rpow hB hu']
    exact rpow_le_rpow hx (adjust_log hℓ hc hr hw _ _) (zero_le_one.trans hp)
  have ha' := canonicalHeight_pos τ
  have hL' := mul_le_mul_of_nonneg_right hL (show 0 ≤ U^p * canonicalHeight τ by positivity)
  rw [mul_assoc L]
  refine le_trans ?_ hL'
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity))
    (show 0 ≤ (ell V^2)⁻¹ by positivity))
  change (ell V^2)⁻¹ * (C*X^p * (K*canonicalHeight τ)) ≤ _
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hC.le) (by positivity))
    (by positivity))
  unfold B
  exact le_of_eq (by ring)

theorem zoom_shape (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) : QuadraticShape (zoomFieldLaw V ν) := by
  intro ε hε
  obtain ⟨_,hd,_,c,K,hc,hK,hb⟩ := TiltLaw.quadratic hρ hl h hV
  obtain ⟨C,p,hC,hp,hs⟩ := cont_shape hε
  let L := (ell V^2)⁻¹ * C * (1+log (max 1 (ell V/c)))^p * K
  refine ⟨max C L,p,hC.trans (le_max_left _ _),hp,fun τ z r hr => ?_⟩
  apply push_except ((hs hl hd τ (ell V*z) r hr).mono
    (mul_le_mul_of_nonneg_right (le_max_left C L) (exp_pos _).le))
    (zoomField_map V ν) (zoomField_embedding hV)
  exact fun _ hf => shape_zoom hV hc (zero_lt_one.trans_le hC) hK hp hr
    (hb τ).2.2.1 (hb τ).2.1 (le_max_right C L) hf

end
end KPZ.Drift
