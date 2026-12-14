module

public import KPZ.Activation.Opportunity
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

namespace KPZ.Activation

open MeasureTheory ProbabilityTheory Set Penalty Road Local
open scoped Classical
noncomputable section

variable {Λ : ℕ} {S T : Set Point} {F G : Inputs → ℝ} {i : Point}


theorem covariance_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    cov[X,Y; μ]^2 ≤ Var[X; μ] * Var[Y; μ] := by
  have hp (u : ℝ) : 0 ≤ Var[Y; μ] * (u*u) + (-2 * cov[X,Y; μ]) * u + Var[X; μ] := by
    have h := variance_nonneg (X-u • Y) μ
    rw [variance_sub hx (hy.const_smul _),variance_smul,covariance_smul_right] at h
    linarith only [h]
  have h := discrim_le_zero hp
  rw [discrim] at h
  linarith only [h]

theorem UnitTest.variance (hf : UnitTest F) (Λ : ℕ) :
    Var[F; inputs Λ] ≤ ∫ ω, F ω ∂inputs Λ := by
  refine (variance_le_expectation_sq hf.meas.aestronglyMeasurable).trans
    (integral_mono (hf.lp Λ).integrable_sq (hf.int Λ) fun ω => ?_)
  exact pow_le_of_le_one (hf.bounds ω).1 (hf.bounds ω).2 (by decide)

theorem centered_variance (hf : UnitTest F) (Λ : ℕ) (S : Set Point) :
    Var[centered Λ S F; inputs Λ] ≤ 1 := by
  have hp := hf.avg Λ S
  refine (variance_le_expectation_sq (centered_lp hf Λ S).aestronglyMeasurable).trans ?_
  have hl : (∫ ω, (centered Λ S F ω)^2 ∂inputs Λ) ≤ ∫ _ω, (1 : ℝ) ∂inputs Λ := by
    refine integral_mono (centered_lp hf Λ S).integrable_sq (integrable_const _) fun ω => ?_
    change (F ω - avg Λ S F ω)^2 ≤ 1
    have h₁ := hf.bounds ω
    have h₂ := hp.bounds ω
    rw [mem_Icc] at h₁ h₂
    nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  simpa using hl

variable {ι : Type*} {J : Finset ι} {B R : ι → Set Point} {A : ι → Inputs → ℝ}

theorem family_variance (ha : ∀ j ∈ J, UnitTest (A j)) (hr : ∀ j ∈ J, Uses (R j) (A j))
    (hd : (J : Set ι).PairwiseDisjoint R) (Λ : ℕ) (B : ι → Set Point) :
    Var[∑ j ∈ J, centered Λ (B j) (A j); inputs Λ] ≤ J.card := by
  have hu (j) (hj : j ∈ J) : Uses (R j) (centered Λ (B j) (A j)) :=
    ((hr j hj).pair (avg_uses (hr j hj) Λ (B j))).comp (fun x => x.1 - x.2)
  have hm (j) (hj : j ∈ J) : Measurable (centered Λ (B j) (A j)) :=
    (ha j hj).meas.sub ((ha j hj).avg Λ (B j)).meas
  rw [IndepFun.variance_sum (fun j hj => centered_lp (ha j hj) Λ (B j))
    (fun i hi j hj hn => (hu i hi).independent (hu j hj) (hm i hi) (hm j hj) (hd hi hj hn) Λ)]
  simpa using Finset.sum_le_sum (s := J) fun j hj => centered_variance (ha j hj) Λ (B j)

theorem family_bound (ha : ∀ j ∈ J, UnitTest (A j)) (hg : UnitTest G)
    (hr : ∀ j ∈ J, Uses (R j) (A j)) (hd : (J : Set ι).PairwiseDisjoint R)
    (hb : ∀ j ∈ J, (B j).Finite) (hu : ∀ j ∈ J, Increasing (B j) (A j))
    (hv : ∀ j ∈ J, Increasing (B j) G) (Λ : ℕ) (q : ℝ) :
    q * (∫ ω, ∑ j ∈ J, opportunity Λ (B j) (A j) G q ω ∂inputs Λ) ≤
      Real.sqrt (J.card * ∫ ω, G ω ∂inputs Λ) := by
  let X := ∑ j ∈ J, centered Λ (B j) (A j)
  have hx : MemLp X 2 (inputs Λ) :=
    memLp_finsetSum' J fun j hj => centered_lp (ha j hj) Λ (B j)
  apply le_trans (b := cov[X,G; inputs Λ])
  · unfold X
    rw [covariance_sum_left' (fun j hj => centered_lp (ha j hj) Λ (B j)) (hg.lp Λ),
      integral_finsetSum _ (fun j hj => (unit_opportunity (ha j hj) hg Λ (B j) q).int Λ),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      opportunity_le (ha j hj) hg (hb j hj) (hu j hj) (hv j hj) Λ q
  apply Real.le_sqrt_of_sq_le
  exact (covariance_sq_le hx (hg.lp Λ)).trans (mul_le_mul (family_variance ha hr hd Λ B)
    (hg.variance Λ) (variance_nonneg _ _) (Nat.cast_nonneg _))

end
end KPZ.Activation
