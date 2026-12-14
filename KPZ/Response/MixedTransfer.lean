module

public import KPZ.Response.Transfer
public import KPZ.Response.FlatStep
public import KPZ.Response.IncrementBounds

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F G : ℤ → Ω → ℝ}
    {A B : ℝ} {R : ℕ} {I : Finset ℤ} {j s t : ℤ} {z : ℤ → ℤ}

theorem priceGap_norm (hF : ∀ i, Measurable (F i)) (h : NormBound μ (windowSup F R) 2 A)
    (hj : j ∈ window 0 R) (hI : I.Nonempty) (hz : ∀ i ∈ I, z i ∈ window 0 R)
    {p : ℤ → ℝ} (hp : I.sup' hI p = 0) :
    NormBound μ (priceGap F j I hI z p) 2 (2*A) := by
  apply (h.const_mul (by norm_num : (0:ℝ) ≤ 2)).mono_ae
    (measurable_priceGap hF _ _ _ _).aestronglyMeasurable
  apply ae_of_all
  intro x
  have h₁ : |pricedMax (F ∘ z) I hI p x - I.sup' hI p| ≤ windowSup F R x :=
    max_difference hI (fun i hi => by simpa using le_windowSup F (hz i hi) x)
  rw [hp,sub_zero] at h₁
  apply le_trans _ (le_abs_self _)
  exact (abs_sub _ _).trans ((add_le_add h₁ (le_windowSup F hj x)).trans_eq
    (two_mul _).symm)

theorem priceGap_error (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i))
    (h : NormBound μ (windowSup (fun i => F i - G i) R) 2 B)
    (hj : j ∈ window 0 R) (hI : I.Nonempty) (hz : ∀ i ∈ I, z i ∈ window 0 R)
    (p : ℤ → ℝ) :
    NormBound μ (priceGap F j I hI z p - priceGap G j I hI z p) 2 (2*B) := by
  apply (h.const_mul (by norm_num : (0:ℝ) ≤ 2)).mono_ae
    ((measurable_priceGap hF _ _ _ _).sub (measurable_priceGap hG _ _ _ _)).aestronglyMeasurable
  apply ae_of_all
  intro x
  let H := fun i => F i - G i
  have h₁ : |pricedMax (F ∘ z) I hI p x - pricedMax (G ∘ z) I hI p x| ≤ windowSup H R x :=
    max_difference hI (fun i hi => by
      simp only [Function.comp_apply,add_sub_add_right_eq_sub]
      exact le_windowSup H (hz i hi) x)
  apply le_trans _ (le_abs_self _)
  simp only [priceGap,Pi.sub_apply]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h₁ (le_windowSup H hj x)).trans_eq
    (two_mul _).symm)

theorem window_increment (hF : ∀ i, Measurable (F i)) (h : NormBound μ (windowSup F R) 2 A)
    (hs : s ∈ window 0 R) (ht : t ∈ window 0 R) :
    NormBound μ (F t - F s) 2 (2*A) := by
  apply (h.const_mul (by norm_num : (0:ℝ) ≤ 2)).mono_ae
    ((hF t).sub (hF s)).aestronglyMeasurable
  apply ae_of_all
  intro x
  apply le_trans _ (le_abs_self _)
  exact (abs_sub _ _).trans ((add_le_add (le_windowSup F ht x) (le_windowSup F hs x)).trans_eq
    (two_mul _).symm)

private theorem product_error [IsProbabilityMeasure μ] {X Y U V : Ω → ℝ}
    (hx : NormBound μ X 2 (2*A)) (hy : NormBound μ Y 2 (2*A))
    (hu : NormBound μ U 2 (2*A)) (hv : NormBound μ V 2 (2*A))
    (h₁ : NormBound μ (X-U) 2 (2*B)) (h₂ : NormBound μ (Y-V) 2 (2*B)) :
    |(∫ x, X x*Y x ∂μ) - ∫ x, U x*V x ∂μ| ≤ 8*A*B := by
  have h := ((h₁.mul hy).add (hu.mul h₂) (by norm_num : (1:ENNReal) ≤ 1))
  have h' : NormBound μ (X*Y-U*V) 1 (8*A*B) := by
    apply (h.mono (by linarith)).congr
    filter_upwards with x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  have he := h'.mean le_rfl
  rw [show (∫ x, (X*Y-U*V) x ∂μ) = (∫ x, X x*Y x ∂μ) - ∫ x, U x*V x ∂μ from
    integral_sub (hx.finite.integrable_mul hy.finite) (hu.finite.integrable_mul hv.finite)] at he
  exact he

theorem priceGap_flat (j : ℤ) (hI : I.Nonempty) (z : ℤ → ℤ) (p : ℤ → ℝ) :
    priceGap flatIncrement j I hI z p = priceGap flatLevel j I hI z p := by
  funext ω
  have h (i : ℤ) : flatIncrement (z i) ω + p i =
      (flatLevel (z i) ω + p i) + (-flatLevel 0 ω) := by
    unfold flatIncrement
    ring
  simp only [priceGap,Pi.sub_apply,pricedMax,Function.comp_apply,h,← Finset.sup'_add]
  unfold flatIncrement
  ring

theorem WindowTransfer.mixed {ρ : ProbabilityMeasure Profile} {N : ℝ≥0}
    (h : WindowTransfer ρ N R A B) (hρ : StationarySlopes ρ)
    (hj : j ∈ window 0 R) (hs : s ∈ window 0 R) (ht : t ∈ window 0 R)
    (hI : I.Nonempty) (hz : ∀ i ∈ I, z i ∈ window 0 R)
    {p : ℤ → ℝ} (hp : I.sup' hI p = 0) :
    |(∫ x, priceGap walk j I hI z p x * increment s t x ∂stationaryLaw ρ) -
      ∫ ω, priceGap flatLevel j I hI z p ω * (flatLevel t ω - flatLevel s ω) ∂clocks N| ≤
      8*A*B := by
  have h₁ := coupledSlopes_law hρ N
  have h₂ := coupledFlat_law ρ N
  let F := fun i => walk i ∘ coupledSlopes
  let G := fun i => flatIncrement i ∘ coupledFlat
  have hF (i) : Measurable (F i) := (measurable_walk i).comp h₁.measurable
  have hG (i) : Measurable (G i) := (measurable_flatIncrement i).comp h₂.measurable
  have hδ : NormBound (coupling ρ N) (windowSup (fun i => F i - G i) R) 2 B := h.error
  have hu := ((priceGap_norm measurable_flatIncrement h.flat hj hI hz hp).comp h₂)
  have hv := ((window_increment measurable_flatIncrement h.flat hs ht).comp h₂)
  have he : NormBound (coupling ρ N) (increment s t ∘ coupledSlopes -
      (flatIncrement t - flatIncrement s) ∘ coupledFlat) 2 (2*B) := by
    apply (window_increment measurable_coupledError h.error hs ht).congr
    filter_upwards with x
    simp only [increment,Pi.sub_apply,Function.comp_apply,coupledError]
    ring
  have hh := product_error ((priceGap_norm measurable_walk h.slope hj hI hz hp).comp h₁)
    (show NormBound (coupling ρ N) (increment s t ∘ coupledSlopes) 2 (2*A) from
      (window_increment measurable_walk h.slope hs ht).comp h₁) hu hv
    (priceGap_error hF hG hδ hj hI hz p) he
  rw [← integral_preserving (f := fun x => priceGap walk j I hI z p x * increment s t x)
    h₁ ((measurable_priceGap measurable_walk j hI z p).mul
    (measurable_increment s t)),← integral_preserving
      (f := fun ω => priceGap flatLevel j I hI z p ω * (flatLevel t ω - flatLevel s ω))
      h₂ ((measurable_priceGap measurable_flatLevel j hI z p).mul
        ((measurable_flatLevel t).sub (measurable_flatLevel s)))]
  have hts : flatIncrement t - flatIncrement s = flatLevel t - flatLevel s := by
    ext ω
    simp only [Pi.sub_apply,flatIncrement]
    ring
  rw [priceGap_flat,hts] at hh
  exact hh

end Response

end
end KPZ
