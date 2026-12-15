module

public import KPZ.Spatial.Clocks
public import KPZ.Spatial.Sites
public import KPZ.Profiles.Compact

@[expose] public section

namespace KPZ.Spatial

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open Drift Intrinsic
variable {σ : LineLaw} {ν : FieldLaw} {τ : Time} {ι : Type} [Fintype ι]
open Interpolation Intervals Fields Calibration Geodesics
variable {n : ℕ} {w α K x y z A q C p u R a b : ℝ} {η η' : Timeline}

@[fun_prop] theorem continuous_reverseField : Continuous Laws.reverseField :=
  ContinuousMap.continuous_precomp Laws.invert

def layer (n : ℕ) (w α : ℝ) := Laws.reverseField ∘ Intrinsic.field n w α

def layerLaw (n : ℕ) (w α : ℝ) := (Intrinsic.law n w α).map Laws.reverseField

theorem layer_law (n : ℕ) (w α : ℝ) :
    MeasurePreserving (layer n w α) process (layerLaw n w α) :=
  (show MeasurePreserving Laws.reverseField (Intrinsic.law n w α : Measure Passage) (layerLaw n w α)
    from ⟨continuous_reverseField.measurable,ProbabilityMeasure.toMeasure_map _ |>.symm⟩).comp
      ⟨measurable_field _ _ _,rfl⟩

theorem layer_eval (hn : 0 < n) (hk : 0 < steps n τ) (w α x y : ℝ) (η : Timeline) :
    fieldAt (layer n w α η) 0 (stepTime n τ).val (stepTime n τ).property x y =
      line (w*y) (fun i => line (w*x) (fun j =>
        -α⁻¹*Q0 (steps n τ) i j (history (steps n τ) η))) := by
  let k := steps n τ
  change rectangle (Interpolation.scale w n (y,-(stepTime n τ).val,x,-0))
    (Intrinsic.value α) η = _
  have ht : (n:ℝ)*(-(stepTime n τ).val) = (Int.cast (-(k:ℤ)) : ℝ) := by
    rw [stepTime_val hn hk,mul_neg,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne',
      Int.cast_neg,Int.cast_natCast]
  have hp : -(k:ℤ) < 0 := neg_neg_of_pos (Nat.cast_pos.mpr hk)
  have hd : duration (-(k:ℝ)) 0 = k := by simp [duration]
  rw [rectangle_apply]
  simp only [rectangle,Interpolation.scale,neg_zero,mul_zero,ht,line_int,Free.line_zero]
  simp only [Intrinsic.value,Pi.smul_apply,smul_eq_mul,Intrinsic.raw,ite_eq_left hp,
    Int.cast_zero,Int.cast_natCast,Int.cast_neg,hd,history,NNReal.coe_natCast,k]

private theorem line_congr {f g : ℤ → ℝ} (h : ∀ i, Corner x i → f i = g i) :
    line x f = line x g := by
  rw [line,line,h _ (.inl rfl),h _ (.inr rfl)]

theorem layer_eq (hn : 0 < n) (hk : 0 < steps n τ)
    (hs : Size w K τ (steps n τ)) (hA : 0 ≤ A) (hq : 1 ≤ q)
    (hC : 1 ≤ C) (hp : 1 ≤ p) (hu : 1 ≤ u) (hR : K*(C+1)*u^p ≤ R)
    (hz : z ∈ Icc a b) (hy : |y-z| ≤ canonicalWidth τ/(4*K))
    (hx : |x-y| ≤ A*u^q*canonicalWidth τ)
    (h : CapturedAt (steps n τ) ((A*K+1)*u^q) (C*u^p) ⌊w*z⌋ (history (steps n τ) η))
    (h' : CapturedAt (steps n τ) ((A*K+1)*u^q) (C*u^p) ⌊w*z⌋ (history (steps n τ) η'))
    (he : history (steps n τ) η (sites w τ R a b) = history (steps n τ) η' (sites w τ R a b))
    (α : ℝ) :
    fieldAt (layer n w α η) 0 (stepTime n τ).val (stepTime n τ).property x y =
      fieldAt (layer n w α η') 0 (stepTime n τ).val (stepTime n τ).property x y := by
  have hu' := zero_lt_one.trans_le hu
  have hc := zero_lt_one.trans_le hC
  have h₁ : K*(C*u^p+1) ≤ R := by
    have he := mul_le_mul_of_nonneg_left (one_le_rpow hu (zero_le_one.trans hp))
      (zero_le_one.trans hs.factor)
    linarith only [he,hR]
  have h₂ : A*u^q*K+1 ≤ (A*K+1)*u^q := by
    linarith only [one_le_rpow hu (zero_le_one.trans hq)]
  rw [layer_eval hn hk,layer_eval hn hk]
  apply line_congr
  intro i hi
  apply line_congr
  intro j hj
  obtain ⟨h₃,h₄⟩ := hs.corners hy hx (by positivity) hi hj
  have hs₀ := (spatialWidth_pos (Nat.cast_pos.mpr hk)).le
  rw [h.eq h' h₃ (h₄.trans (mul_le_mul_of_nonneg_right h₂ hs₀))
    (fun _ => hs.inside h₁ (by positivity) hz) he]

end
end KPZ.Spatial
