module

public import KPZ.Response.Coefficients
public import KPZ.Response.IncrementBounds

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace PriceList

variable {P Q : Measure Heights} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {C ε τ u : ℝ} {s t : ℤ} {R ℓ : ℕ} {L : PriceList}

@[fun_prop] theorem measurable_step (L : PriceList) (τ : ℝ) (s t : ℤ) (u : ℝ) :
    Measurable (fun p : Heights × Heights => L.step τ s t p.1 p.2 u) := by
  unfold step softStep
  fun_prop

theorem linear_norm (L : PriceList) (τ : ℝ) (s t : ℤ) :
    NormBound (P.prod Q) (L.linearCoef τ s t) 2 1 :=
  NormBound.bounded (L.linearCoef_measurable τ s t) zero_le_one (L.linear_bound _ _ _)

theorem quadratic_norm (L : PriceList) (hτ : 0 < τ) (s t : ℤ) :
    NormBound (P.prod Q) (L.quadraticCoef τ s t) 2 (1/τ) :=
  NormBound.bounded (L.quadraticCoef_measurable τ s t) (by positivity)
    (L.quadratic_bound hτ _ _)

private theorem linear_given (h : L.InWindow R) (hP : WalkBounds P C) (hm : MixedAt P R ε)
    (hs : s ∈ window 0 R) (ht : t ∈ window 0 R) (hℓ : t = s+ℓ)
    (hτ : 0 < τ) (hu : 0 < u) (y : Heights) :
    |∫ x, L.linearCoef τ s t (x,y) * increment s t x ∂P| ≤
      2*ε/u + u/τ * (C*√(ℓ:ℝ)) := by
  let F := fun x => L.linearCoef τ s t (x,y) * increment s t x
  let E := fun x => ((L.step τ s t x y u - L.step τ s t x y 0) -
    L.linearCoef τ s t (x,y) * u) * increment s t x
  have hΔ := hP.increment (s := s) (t := t) (ℓ := ℓ) (by omega)
  have hw : NormBound P (fun x => L.linearCoef τ s t (x,y)) 2 1 :=
    NormBound.bounded ((L.linearCoef_measurable τ s t).comp
      (measurable_id.prodMk measurable_const)) zero_le_one (fun x => L.linear_bound _ _ _ _)
  have hi : Integrable F P := hw.finite.integrable_mul hΔ.finite
  have he : NormBound P E 2 (u^2/τ * (C*√(ℓ:ℝ))) := by
    have he' : Measurable E := by
      have hp : Measurable (fun x : Heights => (x,y)) := measurable_id.prodMk measurable_const
      exact ((((L.measurable_step _ _ _ _).comp hp).sub
        ((L.measurable_step _ _ _ _).comp hp)).sub
        (((L.linearCoef_measurable _ _ _).comp hp).mul measurable_const)).mul
          (measurable_increment _ _)
    apply (hΔ.abs.const_mul (by positivity : 0 ≤ u^2/τ)).mono_ae he'.aestronglyMeasurable
    filter_upwards with x
    have hl := (L.weights τ s t x y).linear_bound hτ u
    rw [abs_of_pos hu] at hl
    unfold E
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ u^2/τ * |increment s t x|)]
    exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
  have hm' := hm.smooth_difference hP.second hs ht (by omega) hτ L.nonempty
    (h.min hs) (L.reward s t y u) (L.reward s t y 0)
  have hid : (∫ x, E x ∂P) + u * ∫ x, F x ∂P =
      ∫ x, (smoothPrice τ L.I (fun i => min (L.site i) s) (L.reward s t y u) x -
        smoothPrice τ L.I (fun i => min (L.site i) s) (L.reward s t y 0) x) *
        (walk t x - walk s x) ∂P := by
    rw [← integral_const_mul,← integral_add (he.finite.integrable (by norm_num)) (hi.const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [E,F,step_eq,increment,Pi.sub_apply]
    ring
  rw [← hid] at hm'
  change |∫ x, F x ∂P| ≤ _
  rw [← mul_le_mul_iff_right₀ hu]
  have hb := he.mean (by norm_num)
  rw [mul_add,mul_div_cancel₀ _ hu.ne',← mul_assoc,← mul_div_assoc,← sq]
  nth_rw 1 [← abs_of_pos hu]
  rw [← abs_mul,abs_le]
  constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2,
    (abs_le.mp hm').1,(abs_le.mp hm').2]

/-- Estimate for the first-order term by a positive finite difference. -/
theorem InWindow.linear (h : L.InWindow R) (hP : WalkBounds P C) (hm : MixedAt P R ε)
    (hs : s ∈ window 0 R) (ht : t ∈ window 0 R) (hℓ : t = s+ℓ)
    (hτ : 0 < τ) (hu : 0 < u) :
    |∫ p, L.linearCoef τ s t p * increment s t p.1 ∂P.prod Q| ≤
      2*ε/u + u/τ * (C*√(ℓ:ℝ)) := by
  have hΔ := hP.increment (s := s) (t := t) (ℓ := ℓ) (by omega)
  have hi : Integrable (fun p => L.linearCoef τ s t p * increment s t p.1) (P.prod Q) :=
    (L.linear_norm _ _ _).finite.integrable_mul (hΔ.comp measurePreserving_fst).finite
  rw [integral_prod_symm _ hi]
  exact abs_integral_bounded (linear_given h hP hm hs ht hℓ hτ hu)

end PriceList

end Response

end
end KPZ
