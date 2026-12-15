module

public import KPZ.Jump.Gap.Spread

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

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem Test.integrate_left {φ : Ω × Ξ → ℝ} (hφ : Test B φ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Test B (fun y => ∫ x, φ (x,y) ∂μ) :=
  ⟨hφ.measurable.stronglyMeasurable.integral_prod_left'.measurable,fun _ =>
    (hφ.comp (measurable_id.prodMk measurable_const)).mean μ⟩

theorem Test.integrate_right {φ : Ω × Ξ → ℝ} (hφ : Test B φ)
    (μ : Measure Ξ) [IsProbabilityMeasure μ] :
    Test B (fun x => ∫ y, φ (x,y) ∂μ) :=
  ⟨hφ.measurable.stronglyMeasurable.integral_prod_right'.measurable,fun _ =>
    (hφ.comp (measurable_const.prodMk measurable_id)).mean μ⟩

variable {φ : Data → ℝ} {ψ : Observation → ℝ}

def average (σ : LineLaw) (l z : ℝ) (φ : Data → ℝ) (o : Observation) :=
  ∫ f, φ (pin l z f,o) ∂(σ : Measure Line)

def smear (t : ℝ) (ψ : Observation → ℝ) (o : Observation) :=
  ∫ v, ψ (spread t*v + o.1,o.2) ∂standard

def smoothed (σ : LineLaw) (ν : FieldLaw) (τ : Time) (t a b c : ℝ) (ψ : Observation → ℝ) :=
  ∫ w, smear t ψ (bridge τ a b w,observable τ b c w) ∂(σ.prod ν : Measure Pair)

theorem Test.average (hφ : Test 1 φ) (σ : LineLaw) (l z : ℝ) :
    Test 1 (Jump.average σ l z φ) :=
  (hφ.comp (((measurable_pin l z).comp measurable_fst).prodMk measurable_snd)).integrate_left
    (σ : Measure Line)

theorem Test.smear (hψ : Test 1 ψ) (t : ℝ) : Test 1 (Jump.smear t ψ) :=
  (hψ.comp (show Measurable (fun p : ℝ × Observation =>
    (spread t*p.1 + p.2.1,p.2.2)) by fun_prop)).integrate_left standard

theorem independent_mean (σ : LineLaw) (ν : FieldLaw) (τ : Time) (l c : ℝ)
    (ht : 2 ≤ t) (hz : b-z = buffer t) (ha : b-a = short t) (hφ : Test 1 φ) :
    (∫ v, φ (independentData τ l z a b c v) ∂splitLaw σ ν z a) =
      smoothed σ ν τ t a b c (average σ l z φ) := by
  have hi := hφ.comp (measurable_independentData τ l z a b c)
  simp only [Function.comp_def] at hi
  rw [splitLaw,integral_prod_symm _ (hi.integrable _),smoothed]
  apply integral_congr_ae
  filter_upwards with w
  have hj := hi.comp (show Measurable (fun v : Line × ℝ => (v,w)) by fun_prop)
  simp only [Function.comp_def] at hj
  rw [integral_prod_symm _ (hj.integrable _)]
  exact (mean_map (spread_law ht hz ha) ((hφ.average σ l z).measurable.comp
    (show Measurable (fun v : ℝ => (v + bridge τ a b w,observable τ b c w)) by fun_prop))).symm

def testCoefficient (t : ℝ) (i j : ℕ) (ψ : Observation → ℝ) (o : Line) :=
  ∫ v, coefficient i j v * ψ (spread t*v,o) ∂standard

def gaussianCost := 1 + ∫ v, exp (1*|v|+1) ∂standard

theorem gaussianCost_pos : 0 < gaussianCost :=
  add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ => (exp_pos _).le)

theorem Test.coefficient (hψ : Test 1 ψ) (t : ℝ) (i j : ℕ) :
    Test gaussianCost (testCoefficient t i j ψ) := by
  have hm : Measurable (fun p : ℝ × Line => Jump.coefficient i j p.1 * ψ (spread t*p.1,p.2)) := by
    have := hψ.measurable
    unfold Jump.coefficient
    fun_prop
  refine ⟨hm.stronglyMeasurable.integral_prod_left'.measurable,fun o => ?_⟩
  rw [testCoefficient,← Real.norm_eq_abs]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply norm_integral_le_of_norm_le (integral_exp_absolute 1)
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hψ.bound _)).trans (coefficient_bound _ _ v)

theorem Test.expansion (hψ : Test 1 ψ) (ht : 2 ≤ t) (k : ℕ) (x : ℝ) (o : Line) :
    |Jump.smear t ψ (x,o) -
      (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        (x/spread t)^(i+2*j)*testCoefficient t i j ψ o)| ≤
      gaussianError k * (|x/spread t|^k + |x/spread t|^(3*k)) := by
  have he := integral_error k (x/spread t) (hψ.comp
    (show Measurable (fun v : ℝ => (spread t*v,o)) by fun_prop))
  simp only [Function.comp_apply,mul_add (spread t),mul_div_cancel₀ _ (spread_pos ht).ne'] at he
  exact he

end
end KPZ.Jump
