module

public import KPZ.Jump.Move.Fill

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

namespace Interpolation

variable {μ μ' : Measure Duo} {D₀ : Duo → Duo} {Ψ : Duo × Line → ℝ} {φ : Duo → ℝ}

theorem left_joint (Γ : Interpolation μ μ' D₀ ε) (hΨ : Test 1 Ψ) :
    |(∫ w, ∫ u : unitInterval, Ψ (D₀ w,Γ.left.fn (D₀ w,u)) ∂volume ∂μ) -
      ∫ w, Ψ (D₀ w,w.1) ∂μ'| ≤ ε := by
  rw [← Γ.left.restore _ hΨ]
  exact Γ.data ((hΨ.comp (measurable_fst.prodMk Γ.left.measurable)).integrate_right volume)

theorem right_joint (Γ : Interpolation μ μ' D₀ ε) (hΨ : Test 1 Ψ) :
    |(∫ w, ∫ u : unitInterval, Ψ (D₀ w,Γ.right.fn (D₀ w,u)) ∂volume ∂μ') -
      ∫ w, Ψ (D₀ w,w.2) ∂μ| ≤ ε := by
  rw [← Γ.right.restore _ hΨ,abs_sub_comm]
  exact Γ.data ((hΨ.comp (measurable_fst.prodMk Γ.right.measurable)).integrate_right volume)

variable [IsProbabilityMeasure μ]

theorem initial (Γ : Interpolation μ μ' (cut l z b c) ε) (hφ : Test 1 φ)
    (he : ∀ w : Duo, φ w = φ (w.1,portion b c w.2)) :
    |(∫ w, φ w ∂Γ.law) - ∫ w, φ w ∂μ'| ≤ ε := by
  rw [Γ.forward hφ]
  have h₁ := Γ.left_joint (hφ.comp
    (show Measurable (fun w : Duo × Line => (w.2,w.1.2)) by fun_prop))
  have h₂ (w : Duo) (u : unitInterval) :
      φ (Γ.left.fn (cut l z b c w,u),w.2) =
        φ (Γ.left.fn (cut l z b c w,u),portion b c w.2) := he _
  simp_rw [h₂]
  rw [integral_congr_ae (ae_of_all _ he)]
  exact h₁

theorem final (Γ : Interpolation μ μ' (cut l z b c) ε) (hφ : Test 1 φ)
    (he : ∀ w : Duo, φ w = φ (portion l z w.1,w.2)) :
    |(∫ w, φ w ∂Γ.law) - ∫ w, φ w ∂μ| ≤ 2*ε := by
  rw [two_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (Γ.backward hφ) ?_)
  have h₁ := Γ.right_joint (hφ.comp
    (show Measurable (fun w : Duo × Line => (w.1.1,w.2)) by fun_prop))
  have h₂ (w : Duo) (u : unitInterval) :
      φ (w.1,Γ.right.fn (cut l z b c w,u)) =
        φ (portion l z w.1,Γ.right.fn (cut l z b c w,u)) := he _
  simp_rw [h₂]
  rw [integral_congr_ae (ae_of_all _ he)]
  exact h₁

end Interpolation

end
end KPZ.Jump
