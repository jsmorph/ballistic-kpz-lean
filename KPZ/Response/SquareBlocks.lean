module

public import KPZ.Response.BlockVariance

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

def spatialMoment (P : Measure Heights) (ℓ : ℕ) :=
  ∫ x, (walk ℓ x)^2 ∂P

/-- The estimate (plb-variance) on the stationary slope law. -/
def VarianceRate (P : Measure Heights) (V : ℝ≥0) : Prop :=
  ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ ℓ : ℕ, 0 < ℓ →
    |spatialMoment P ℓ - V*ℓ| ≤ A*ℓ*(ℓ:ℝ)^(-δ)

variable {P : Measure Heights} [IsProbabilityMeasure P] {V : ℝ≥0} {ν K : ℝ} {ℓ : ℕ}

omit [IsProbabilityMeasure P] in
theorem segment_moment (ht : ∀ i, MeasurePreserving (translate i) P P) (a : ℤ) (ℓ : ℕ) :
    (∫ x, (segment a ℓ x)^2 ∂P) = spatialMoment P ℓ := by
  have he : segment a ℓ = walk ℓ ∘ translate a := by rw [segment,increment_eq,add_sub_cancel_left]
  rw [he,spatialMoment]
  exact integral_preserving (ht a) (f := fun x => (walk ℓ x)^2) (by fun_prop)

theorem SquareDecay.block_mean (h : SquareDecay P ν K)
    (ht : ∀ i, MeasurePreserving (translate i) P P) (hℓ : 0 < ℓ)
    (m : ℕ) (a : ℤ) (V : ℝ≥0) :
    (∫ x, blockSquares V ℓ m a x ∂P) = m * (spatialMoment P ℓ - V*ℓ) := by
  let z := gridPoint a ℓ
  let X := fun i (x : Heights) => (segment (z i) ℓ x)^2 - (V:ℝ)*ℓ
  have he : blockSquares V ℓ m a = fun x => ∑ i ∈ Finset.range m, X i x := by
    funext x
    simp only [blockSquares,squareError,X,z,segment,gridPoint_succ]
  have hi (i : ℕ) : Integrable (fun x => (segment (z i) ℓ x)^2) P :=
    (h.finite ℓ hℓ _).integrable (by norm_num)
  have hx (i : ℕ) : Integrable (X i) P := (hi i).sub (integrable_const _)
  have hu (i : ℕ) : (∫ x, X i x ∂P) = spatialMoment P ℓ - V*ℓ := by
    unfold X
    rw [integral_sub (hi i) (integrable_const _),segment_moment ht,integral_const,
      probReal_univ,one_smul]
  rw [he,integral_finsetSum _ (fun i _ => hx i)]
  simp only [hu,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem norm_of_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {A B : ℝ} (hX : MemLp X 2 μ)
    (hA : 0 ≤ A) (hv : Var[X; μ] ≤ A^2) (hm : |∫ x, X x ∂μ| ≤ B) :
    NormBound μ X 2 (A+B) := by
  have hB := (abs_nonneg _).trans hm
  have he : (lpNorm X 2 μ)^2 = ∫ x, (X^2) x ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hX.aestronglyMeasurable]
    norm_num [Real.norm_eq_abs]
    simpa using Real.rpow_inv_natCast_pow
      (integral_nonneg (μ := μ) (fun x => sq_nonneg (X x))) (by decide : 2 ≠ 0)
  refine ⟨hX,(sq_le_sq₀ lpNorm_nonneg (by positivity : 0 ≤ A+B)).mp ?_⟩
  rw [he]
  rw [variance_eq_sub hX] at hv
  have hh := sq_le_sq' (abs_le.mp hm).1 (abs_le.mp hm).2
  nlinarith

theorem EndpointMixing.square_blocks (h : EndpointMixing P)
    (hd : Diffusive P) (ht : ∀ i, MeasurePreserving (translate i) P P)
    (hv : VarianceRate P V) : SquareBlocks P V := by
  obtain ⟨ν,K,hν,hK,hh⟩ := h.square_decay hd ht
  obtain ⟨δ,A,hδ,hA,he⟩ := hv
  let γ := min (min δ (1/4)) (ν/4)
  have hγ : 0 < γ := by unfold γ; positivity
  have h₁ : γ ≤ 1/4 := (min_le_left _ _).trans (min_le_right _ _)
  have h₂ : γ ≤ ν/4 := min_le_right _ _
  have h₃ : γ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨γ,√(6*K)+A,hγ,by positivity,?_⟩
  intro ℓ m hℓ hm a
  obtain ⟨hf,hvar⟩ := hh.block_variance hν hK h₁ h₂ hm hℓ a V
  have hb : |∫ x, blockSquares V ℓ m a x ∂P| ≤ m*(A*ℓ*(ℓ:ℝ)^(-γ)) := by
    rw [hh.block_mean ht hℓ,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (he ℓ hℓ).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hℓ) (neg_le_neg h₃)) (by positivity))
  have hv' : Var[blockSquares V ℓ m a; P] ≤ (√(6*K)*(m*ℓ*(m:ℝ)^(-γ)))^2 := by
    rw [mul_pow,sq_sqrt (by positivity)]
    exact hvar
  apply (norm_of_variance hf (by positivity) hv' hb).mono
  have hx : 0 ≤ m*ℓ*(√(6*K)*(ℓ:ℝ)^(-γ) + A*(m:ℝ)^(-γ)) := by positivity
  linarith

end Response

end
end KPZ
