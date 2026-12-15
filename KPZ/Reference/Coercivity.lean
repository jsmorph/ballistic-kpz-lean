module

public import KPZ.Reference.Padding

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}
open Comparison.Endpoint

theorem fixed_bound (hq : QuadraticShape Q) (τ : Time) (K : ℝ) :
    ∀ᵐ F ∂(Q : Measure Passage), ∃ M : ℝ, ∀ x y : ℝ, |x| ≤ K →
      fieldAt F 0 τ.val τ.property x y ≤ M - (y-x)^2/τ.val/2 := by
  obtain ⟨C,p,hC,hp,h⟩ := hq (1/2) (by norm_num)
  rw [ae_iff,← measureReal_eq_zero_iff (measure_ne_top _ _)]
  apply le_antisymm _ measureReal_nonneg
  have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  apply (h τ 0 r hr).imp
  intro F hF
  refine ⟨C*(r+log (2+K/canonicalWidth τ))^p*canonicalHeight τ,fun x y hx => ?_⟩
  have ha := (abs_le.mp (hF x y x (Or.inl rfl))).2
  have ht := τ.property
  rw [sub_zero,squareCost_apply,
    show τ.val*((y-x)/τ.val)^2 = (y-x)^2/τ.val by field_simp] at ha
  have hw := canonicalWidth_pos τ
  have hh := canonicalHeight_pos τ
  have he : 0 ≤ log (2+|x|/canonicalWidth τ) :=
    log_nonneg (by linarith only [show 0 ≤ |x|/canonicalWidth τ by positivity])
  apply le_trans (b := C*(r+log (2+|x|/canonicalWidth τ))^p*canonicalHeight τ -
      (y-x)^2/τ.val/2) (by linarith only [ha])
  gcongr

theorem interval_estimate (hQ : Laws.Invariants Q) (h₂ : CompactSecond Q)
    (hs : ∀ᵐ F ∂(Q : Measure Passage), Superadditive F)
    (hq : QuadraticShape Q) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᵐ F ∂(Q : Measure Passage), ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ,
      ∀ s t : ℝ, -K ≤ s → ∀ h : s < t, t ≤ K → ∀ x y : ℝ, |x| ≤ K →
        fieldAt F s t h x y ≤ M - c*(y-x)^2 := by
  let τ : Time := ⟨2*(K+1),by change 0 < _; positivity⟩
  have hp : 0 < τ.val := τ.property
  filter_upwards [pad hQ h₂ hs K,(hQ.translations 0 (-(K+1))).quasiMeasurePreserving.ae
    (fixed_bound hq τ K)] with F hu hv
  obtain ⟨B,hB,hb⟩ := hu
  obtain ⟨A,ha⟩ := hv
  refine ⟨1/(4*τ.val),by positivity,A+B*(4+2*K)+B^2*τ.val,
    fun s t hs h ht x y hx => ?_⟩
  have h₁ := hb s t hs h ht x y (by linarith)
  have h₂ := ha x y hx
  have hh : τ.val + -(K+1) = K+1 := by change 2*(K+1) + _ = _; ring
  simp only [fieldAt,shiftField,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    add_zero,zero_add,hh] at h₂
  have hb' : |y| ≤ |y-x|+K := by linarith only [abs_sub_abs_le_abs_sub y x,hx]
  have he : B*|y-x| ≤ B^2*τ.val+(y-x)^2/τ.val/4 := by
    field_simp
    nlinarith only [sq_nonneg (2*B*τ.val-|y-x|),sq_abs (y-x)]
  rw [show 1/(4*τ.val)*(y-x)^2 = (y-x)^2/τ.val/4 by field_simp]
  unfold fieldAt at *
  linarith only [h₁,h₂,he,mul_le_mul_of_nonneg_left hx hB,
    mul_le_mul_of_nonneg_left hb' hB]

theorem interval_bound (hQ : Laws.Limit Q) (hq : QuadraticShape Q) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᵐ F ∂(Q : Measure Passage), ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ,
      ∀ s t : ℝ, -K ≤ s → ∀ h : s < t, t ≤ K → ∀ x y : ℝ, |x| ≤ K →
        fieldAt F s t h x y ≤ M - c*(y-x)^2 :=
  interval_estimate hQ.toInvariants (fun L hL => hQ.moments L hL 2 (by norm_num))
    (hQ.geometry.mono fun _ h s u t hs ht x z y =>
      (h.composition s u t hs ht x y).2 (mem_range_self z)) hq K hK

theorem coercivity (hQ : Laws.Limit Q) (hq : QuadraticShape Q) : Coercivity Q := by
  refine ⟨1,one_pos,ae_all_iff.mpr fun K => ?_⟩
  filter_upwards [interval_bound hQ hq K (by positivity)] with F hF _
  obtain ⟨c,hc,A,hA⟩ := hF
  refine ⟨c,hc,A,fun {s t x} h y => ?_⟩
  rw [one_add_one_eq_two,rpow_two,sq_abs]
  exact hA s t h.left.le h.forward h.right.le x y h.first.le

end
end KPZ.Reference
