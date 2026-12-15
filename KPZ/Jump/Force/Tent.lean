module

public import KPZ.Jump.Force.Translation

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

namespace Force

def tent (x δ : ℝ) :=
  slope (x-δ^2) x (x+δ^2) (16/δ) (-16/δ)

def tilt (x δ : ℝ) (w : Pair) :=
  exp (energy (x-δ^2) x (x+δ^2) (16/δ) (-16/δ) w.1)

def moment (k : ℕ) := exp (128*((k:ℝ)^2-k))

theorem tilt_moment (h : Brownian.Law σ 2) (ν : FieldLaw) (hδ : 0 < δ)
    (x : ℝ) (k : ℕ) :
    (∫ w, tilt x δ w ^ k ∂(σ.prod ν : Measure Pair)) = moment k := by
  let p := (k:ℝ)*(16/δ)
  let q := (k:ℝ)*(-16/δ)
  have he (w : Pair) : tilt x δ w ^ k =
      moment k * exp (energy (x-δ^2) x (x+δ^2) p q w.1) := by
    rw [tilt,← exp_nat_mul,moment,← exp_add]
    congr 1
    unfold energy p q
    field_simp
    ring
  have hm : MeasurePreserving Prod.fst (σ.prod ν : Measure Pair) σ := measurePreserving_fst
  have hl : x-δ^2 < x := sub_lt_self _ (by positivity)
  have hr : x < x+δ^2 := lt_add_of_pos_right _ (by positivity)
  simp_rw [he]
  rw [integral_const_mul,mean_map hm (continuous_energy _ _ _ _ _).measurable.exp,
    mass h ν hl hr,mul_one]

theorem tilt_finite (h : Brownian.Law σ 2) (ν : FieldLaw) (hδ : 0 < δ)
    (x : ℝ) (k : ℕ) :
    Integrable (fun w => tilt x δ w ^ k) (σ.prod ν : Measure Pair) := by
  by_contra hn
  have he := tilt_moment h ν hδ x k
  rw [integral_undef hn] at he
  exact (exp_pos _).ne he

theorem tent_cost (h : Brownian.Law σ 2) (ν : FieldLaw) (hδ : 0 < δ)
    (x : ℝ) (hu : 0 < u) (k : ℕ) {S : Set Pair} (hs : MeasurableSet S) :
    (σ.prod ν : Measure Pair).real (addDrift (tent x δ) ⁻¹' S) ≤
      u*(σ.prod ν : Measure Pair).real S + moment (k+1)/u^k := by
  let μ := (σ.prod ν : Measure Pair)
  let Z := tilt x δ
  let I := S.indicator (1 : Pair → ℝ)
  have hI : Test 1 I := indicator_test hs
  have hZ : Measurable Z :=
    (continuous_energy _ _ _ _ _).measurable.exp.comp measurable_fst
  have h₁ := (hI.integrable μ).const_mul u
  have h₂ := (tilt_finite h ν hδ x (k+1)).div_const (u^k)
  have he (w : Pair) :
      |Z w * I w| ≤ u * I w + Z w^(k+1)/u^k := by
    have hw : 0 < Z w := exp_pos _
    by_cases hw' : w ∈ S
    · rw [show I w = 1 from indicator_of_mem hw' _,mul_one,mul_one,abs_of_pos hw]
      rcases le_total (Z w) u with hi|hi
      · exact hi.trans (le_add_of_nonneg_right (by positivity))
      apply le_add_of_nonneg_of_le hu.le
      rw [le_div_iff₀ (by positivity),pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hi _) hw.le
    rw [show I w = 0 from indicator_of_notMem hw' _,mul_zero,mul_zero,abs_zero,zero_add]
    positivity
  have hl : x-δ^2 < x := sub_lt_self _ (by positivity)
  have hr : x < x+δ^2 := lt_add_of_pos_right _ (by positivity)
  have hf := (shift h hl hr (16/δ) (-16/δ)).2 ν hI.measurable
  change (∫ w, I (addDrift (tent x δ) w) ∂μ) = ∫ w, Z w * I w ∂μ at hf
  have hg : (∫ w, I (addDrift (tent x δ) w) ∂μ) =
      μ.real (addDrift (tent x δ) ⁻¹' S) :=
    integral_indicator_one (hs.preimage (continuous_addDrift _).measurable)
  rw [← hg,hf]
  have hi := norm_integral_le_of_norm_le (f := fun w => Z w*I w)
    (h₁.add h₂) (ae_of_all _ (fun w => by rw [Real.norm_eq_abs];exact he w))
  simp only [Pi.add_apply,Real.norm_eq_abs] at hi
  rw [integral_add h₁ h₂,integral_const_mul,integral_div,tilt_moment h ν hδ,
    show (∫ w, I w ∂μ) = μ.real S from integral_indicator_one hs] at hi
  exact (le_abs_self _).trans hi

theorem tent_value (hδ : 0 < δ) (hx : δ^2 ≤ |v-x|) :
    tent x δ x - tent x δ v = 16*δ := by
  have hl : x-δ^2 ≤ x := sub_le_self _ (by positivity)
  have hr : x ≤ x+δ^2 := le_add_of_nonneg_right (by positivity)
  unfold tent slope
  rw [ContinuousMap.add_apply,ContinuousMap.add_apply]
  rcases le_total v x with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hx
    rw [segment_left hl (show v ≤ x-δ^2 by linarith),
      segment_left hr h,add_sub_add_right_eq_sub,segment_change hl]
    field_simp
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hx
  rw [segment_right hr (show x+δ^2 ≤ v by linarith),segment_right hl h,
    add_sub_add_left_eq_sub,← neg_sub (Drift.segment _ _ _ (x+δ^2)),
    segment_change hr]
  field_simp
  ring

end Force

end
end KPZ.Jump
