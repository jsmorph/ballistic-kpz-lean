module

public import KPZ.Jump.Average.Probe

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

namespace Average

open Fixed

variable {P Q₀ : FieldLaw} {ρ : ProbabilityMeasure ℝ} {μ μ' : Measure Duo}
    {S T₀ : Set ℝ} {θ : Params}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']

theorem real_marginal (hm : Marginal μ μ' S T₀ ε) (ρ : ProbabilityMeasure ℝ)
    (P Q : FieldLaw) {φ : Sample → ℝ} (hφ : Test 1 φ)
    (hv : ∀ W Z, Visible S T₀ (fun v => φ (W,v,Z))) :
    |(∫ w, φ w ∂law ρ μ P Q) - ∫ w, φ w ∂law ρ μ' P Q| ≤ ε := by
  have hj := hφ.integrate_left (ρ : Measure ℝ)
  rw [law,law,integral_prod_symm _ (hφ.integrable _),integral_prod_symm _ (hφ.integrable _),
    integral_prod _ (hj.integrable _),integral_prod _ (hj.integrable _)]
  refine hm _ (hj.integrate_right (Q.prod P : Measure (Passage × Passage))) ?_
  intro v w hi ho
  apply integral_congr_ae
  filter_upwards with Z
  apply integral_congr_ae
  filter_upwards with W
  exact hv W Z v w hi ho

theorem mean_marginal (hm : Marginal μ μ' S T₀ ε) (ρ : ProbabilityMeasure ℝ)
    (P Q : FieldLaw) (θ : Params) (hs : IsCompact S) (ht : IsCompact T₀) :
    ‖mean θ ρ μ P Q S T₀ - mean θ ρ μ' P Q S T₀‖ ≤ 2*ε := by
  have hc := continuous_probe θ hs ht
  have hr := real_marginal hm ρ P Q (φ := fun w => (probe θ S T₀ w).re)
    ⟨(Complex.continuous_re.comp hc).measurable,fun w =>
      (Complex.abs_re_le_norm _).trans_eq (norm_probe _ _ _ _)⟩
    (fun W Z v w hi ho => congrArg Complex.re (probe_eq hi ho θ W Z))
  have hi := real_marginal hm ρ P Q (φ := fun w => (probe θ S T₀ w).im)
    ⟨(Complex.continuous_im.comp hc).measurable,fun w =>
      (Complex.abs_im_le_norm _).trans_eq (norm_probe _ _ _ _)⟩
    (fun W Z v w hi ho => congrArg Complex.im (probe_eq hi ho θ W Z))
  have hu := integrable_probe θ hs ht (law ρ μ P Q)
  have hv := integrable_probe θ hs ht (law ρ μ' P Q)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [mean,mean,Complex.sub_re,Complex.sub_im,two_mul]
  change |RCLike.re (∫ w, probe θ S T₀ w ∂law ρ μ P Q) -
      RCLike.re (∫ w, probe θ S T₀ w ∂law ρ μ' P Q)| +
    |RCLike.im (∫ w, probe θ S T₀ w ∂law ρ μ P Q) -
      RCLike.im (∫ w, probe θ S T₀ w ∂law ρ μ' P Q)| ≤ _
  rw [← integral_re hu,← integral_re hv,← integral_im hu,← integral_im hv]
  exact add_le_add hr hi

end Average

end
end KPZ.Jump
