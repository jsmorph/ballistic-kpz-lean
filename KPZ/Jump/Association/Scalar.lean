module

public import KPZ.Jump.Control.Theorem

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
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν₀ : Measure Ξ} [IsProbabilityMeasure ν₀]
  {φ ψ : Ω → ℝ}

theorem Test.mul (hφ : Test 1 φ) (hψ : Test 1 ψ) : Test 1 (fun w => φ w*ψ w) := by
  refine ⟨hφ.measurable.mul hψ.measurable,fun w => ?_⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hψ.bound _)).trans (hφ.bound _)

def Opposite (μ : Measure Ω) (φ ψ : Ω → ℝ) :=
  (∫ x, φ x*ψ x ∂μ) ≤ (∫ x, φ x ∂μ)*(∫ x, ψ x ∂μ)

theorem scalar_opposite (hφ : Test 1 φ) (hψ : Test 1 ψ)
    (h : ∀ x y, (φ x-φ y)*(ψ x-ψ y) ≤ 0) : Opposite μ φ ψ := by
  have hi := (hφ.mul hψ).integrable μ
  have hj (x : Ω) :
      φ x*ψ x + (∫ y, φ y*ψ y ∂μ) ≤
        φ x*(∫ y, ψ y ∂μ) + (∫ y, φ y ∂μ)*ψ x := by
    have he := integral_mono ((integrable_const (φ x*ψ x)).add hi)
      (((hψ.integrable μ).const_mul (φ x)).add ((hφ.integrable μ).mul_const (ψ x)))
      (fun y => by simp only [Pi.add_apply]; linarith only [h x y])
    simp only [Pi.add_apply] at he
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
      integral_add ((hψ.integrable μ).const_mul _) ((hφ.integrable μ).mul_const _),
      integral_const_mul,integral_mul_const] at he
    exact he
  have he := integral_mono (hi.add (integrable_const (∫ y, φ y*ψ y ∂μ)))
    (((hφ.integrable μ).mul_const (∫ y, ψ y ∂μ)).add
      ((hψ.integrable μ).const_mul (∫ y, φ y ∂μ))) hj
  simp only [Pi.add_apply] at he
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_add ((hφ.integrable μ).mul_const _) ((hψ.integrable μ).const_mul _),
    integral_mul_const,integral_const_mul] at he
  unfold Opposite
  linarith only [he]

theorem product_opposite {F G : Ω × Ξ → ℝ} (hf : Test 1 F) (hg : Test 1 G)
    (h : ∀ x, ∀ y z, (F (x,y)-F (x,z))*(G (x,y)-G (x,z)) ≤ 0)
    (he : Opposite μ (fun x => ∫ y, F (x,y) ∂ν₀) (fun x => ∫ y, G (x,y) ∂ν₀)) :
    Opposite (μ.prod ν₀) F G := by
  have hfg := hf.mul hg
  unfold Opposite
  rw [integral_prod _ (hfg.integrable _),integral_prod _ (hf.integrable _),
    integral_prod _ (hg.integrable _)]
  apply le_trans _ he
  exact integral_mono ((hfg.integrate_right ν₀).integrable μ)
    (((hf.integrate_right ν₀).mul (hg.integrate_right ν₀)).integrable μ)
    (fun x => scalar_opposite (hf.comp (measurable_const.prodMk measurable_id))
      (hg.comp (measurable_const.prodMk measurable_id)) (h x))

def Ordered (x : ℝ) (s : Finset ℝ) (f g : Line) :=
  ∀ y ∈ s, f y - f x ≤ g y - g x

def Associated (σ : LineLaw) (x : ℝ) (s : Finset ℝ) :=
  ∀ φ ψ : Line → ℝ, Test 1 φ → Test 1 ψ →
    (∀ f g, Ordered x s f g → φ g ≤ φ f ∧ ψ f ≤ ψ g) →
      Opposite (σ : Measure Line) φ ψ

theorem associated_zero (σ : LineLaw) (x : ℝ) {s : Finset ℝ} (h : ∀ y ∈ s, y = x) :
    Associated σ x s := by
  intro φ ψ hφ hψ hfg
  apply scalar_opposite hφ hψ
  intro f g
  have hi := hfg f g (fun y hy => by simp only [h y hy,sub_self,le_refl])
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.1) (sub_nonpos.mpr hi.2)

end
end KPZ.Jump
