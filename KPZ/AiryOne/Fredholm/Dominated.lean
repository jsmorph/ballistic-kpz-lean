module

public import KPZ.AiryOne.Fredholm.Threshold
public import KPZDirectedLandscape.Fredholm.Limit.Dominated
public import KPZDirectedLandscape.Fredholm.Envelope.Admissible

@[expose] public section

namespace KPZ.AiryOne

open MeasureTheory Filter Set Topology KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {m k : ℕ} {x y u v A B c M : ℝ} {ξ b : Fin m → ℝ}

open Fredholm Real

variable {C : ℝ} {K : MatrixKernel m} {F : ℕ → MatrixKernel m}

def amount (x y : Tag m) := x.1.val*x.2 - y.1.val*y.2 + (x.2+y.2)/2

def Envelope (b : Fin m → ℝ) (C : ℝ) (K : MatrixKernel m) :=
  ∀ x ∈ thresholdSet b, ∀ y ∈ thresholdSet b, exp (amount x y) * |K x y| ≤ C

def weight (b : Fin m → ℝ) (w : ThresholdPoint b) : ℝˣ :=
  Units.mk0 (exp (w.val.1.val*w.val.2)) (exp_ne_zero _)

def adjusted (b : Fin m → ℝ) (K : MatrixKernel m) :=
  conjugate (weight b) (sampled b K)

theorem adjusted_eq (b : Fin m → ℝ) (K : MatrixKernel m) (x y : ThresholdPoint b) :
    adjusted b K x y = exp (x.val.1.val*x.val.2-y.val.1.val*y.val.2) * K x.val y.val := by
  simp only [adjusted,conjugate,weight,sampled,Units.val_mk0,exp_sub,div_eq_mul_inv]
  ring

theorem measurable_adjusted (b : Fin m → ℝ) (hK : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry (adjusted b K)) := by
  let d (x : ThresholdPoint b) := (x.val.1.val:ℝ)*x.val.2
  have hd : Measurable d := ((measurable_of_countable fun i : Fin m => (i.val:ℝ)).comp
    measurable_subtype_coe.fst).mul measurable_subtype_coe.snd
  have hV : Measurable (fun w : ThresholdPoint b × ThresholdPoint b => (w.1.val,w.2.val)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd)
  have he : Function.uncurry (adjusted b K) = fun w =>
      exp (d w.1-d w.2) * K w.1.val w.2.val := by funext w; exact adjusted_eq b K w.1 w.2
  rw [he]
  exact ((hd.comp measurable_fst).sub (hd.comp measurable_snd)).exp.mul (hK.comp hV)

def tail (b : Fin m → ℝ) (x : ThresholdPoint b) := exp (-x.val.2/2)

theorem Envelope.adjusted_bound (h : Envelope b C K) (x y : ThresholdPoint b) :
    ‖adjusted b K x y‖ ≤ (C*tail b x) * tail b y := by
  rw [Real.norm_eq_abs,adjusted_eq,abs_mul,abs_of_pos (exp_pos _)]
  have he := h x.val x.property y.val y.property
  rw [tail,tail,mul_assoc,← exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [mul_right_comm,← exp_add]
  unfold amount
  ring_nf
  exact le_rfl

theorem series_limit (b : Fin m → ℝ) (hf : ∀ n, Measurable (Function.uncurry (F n)))
    (hl : ∀ x y, Tendsto (fun n => F n x y) atTop (𝓝 (K x y)))
    (hc : 0 < C) (hb : ∀ᶠ n in atTop, Envelope b C (F n)) :
    let : SigmaFinite (fredholmMeasure b) := sigmaFinite_fredholmMeasure b
    IsAdmissible (fredholmMeasure b) K ∧
      Tendsto (fun n => series b (F n)) atTop (𝓝 (series b K)) := by
  intro _
  let μ := thresholdMeasure b
  let : SigmaFinite μ := sigmaFinite_thresholdMeasure b
  have hm : Measurable (Function.uncurry K) :=
    measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr fun w => hl w.1 w.2)
  have he : Envelope b C K := by
    intro x hx y hy
    exact le_of_tendsto ((hl x y).abs.const_mul (exp (amount x y)))
      (hb.mono fun n h => h x hx y hy)
  have h₁ (x : ThresholdPoint b) : 0 ≤ C*tail b x := mul_nonneg hc.le (exp_pos _).le
  have h₂ (x : ThresholdPoint b) : 0 ≤ tail b x := (exp_pos _).le
  have hi : Integrable (fun x => C*tail b x * tail b x) μ := by
    simp only [tail,mul_assoc,← exp_add,add_halves]
    exact (integrable_tail b).const_mul C
  have hK : IsAdmissible μ (adjusted b K) :=
    isAdmissible_of_bound (measurable_adjusted b hm).stronglyMeasurable h₁ h₂ hi he.adjusted_bound
  refine ⟨transfer_admissible b K ((isAdmissible_conjugate_iff _ _).mp hK),?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  have hn (n : ℕ) : Envelope b C (F (n+N)) := hN _ (Nat.le_add_left _ _)
  have hd (n : ℕ) : IsAdmissible μ (adjusted b (F (n+N))) :=
    isAdmissible_of_bound (measurable_adjusted b (hf _)).stronglyMeasurable h₁ h₂ hi
      (hn n).adjusted_bound
  let L (n : ℕ) : Kernel ℝ μ := ⟨_,hd n⟩
  let L₀ : Kernel ℝ μ := ⟨_,hK⟩
  have hs : Tendsto (fun n => detOneSub (L n)) atTop (𝓝 (detOneSub L₀)) := by
    apply tendsto_detOneSub_of_bound h₁ h₂ hi
      (Eventually.of_forall fun n => (hn n).adjusted_bound)
      (ae_of_all _ (fun x => mem_univ x))
    intro x _ y _
    change Tendsto (fun n => adjusted b (F (n+N)) x y) _ (𝓝 (adjusted b K x y))
    simp only [adjusted_eq]
    exact ((hl _ _).comp (tendsto_add_atTop_nat N)).const_mul _
  rw [show detOneSub L₀ = series b K from transfer_series b K (weight b) hK] at hs
  apply (tendsto_add_atTop_iff_nat N).mp
  exact (Tendsto.congr fun n => transfer_series b (F (n+N)) (weight b) (hd n)) hs

end
end KPZ.AiryOne
