module

public import KPZ.Response.SquareTest

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

variable {P : Measure Heights} [IsProbabilityMeasure P]
    {C M ν : ℝ} {a b : ℤ} {ℓ r : ℕ}

private theorem square_scale (hℓ : 0 < ℓ) (hr : 0 < r) (ν C M : ℝ) :
    4*(C*√(ℓ:ℝ))^6 / ((r:ℝ)^(ν/6)*√(ℓ:ℝ))^2 +
      4*((r:ℝ)^(ν/6)*√(ℓ:ℝ))^4 * (M*(r:ℝ)^(-ν)) =
      4*(C^6+M)*ℓ^2 * (r:ℝ)^(-(ν/3)) := by
  have hr' : 0 < (r:ℝ) := by positivity
  have hp : (r:ℝ)^(-(ν/3)) = ((r:ℝ)^(ν/6))⁻¹ ^ 2 := by
    rw [← Real.rpow_neg hr'.le,← Real.rpow_mul_natCast hr'.le]
    congr 1
    push_cast
    ring
  have hq : (r:ℝ)^(-ν) = ((r:ℝ)^(ν/6))⁻¹ ^ 6 := by
    rw [← Real.rpow_neg hr'.le,← Real.rpow_mul_natCast hr'.le]
    congr 1
    push_cast
    ring
  rw [hp,hq,show (ℓ:ℝ)^2 = (√(ℓ:ℝ))^4 by rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt (by positivity)]]
  field_simp

def segment (a : ℤ) (ℓ : ℕ) := increment a (a+ℓ)

def squareCov (P : Measure Heights) (ℓ : ℕ) (a b : ℤ) :=
  covariance (segment a ℓ ^ 2) (segment b ℓ ^ 2) P

structure SquareDecay (P : Measure Heights) (ν K : ℝ) : Prop where
  finite : ∀ ℓ : ℕ, 0 < ℓ → ∀ a, MemLp (segment a ℓ ^ 2) 2 P
  close : ∀ ℓ : ℕ, 0 < ℓ → ∀ a b, |squareCov P ℓ a b| ≤ K*ℓ^2
  far : ∀ ℓ r : ℕ, 0 < ℓ → 0 < r → ∀ a b : ℤ, a+ℓ+(r*ℓ:ℕ) ≤ b →
    |squareCov P ℓ a b| ≤ K*ℓ^2 * (r:ℝ)^(-ν)

theorem EndpointMixing.square_decay (h : EndpointMixing P) (hd : Diffusive P)
    (ht : ∀ i, MeasurePreserving (translate i) P P) :
    ∃ ν K : ℝ, 0 < ν ∧ 0 < K ∧ SquareDecay P ν K := by
  obtain ⟨ν,M,hν,hM,h⟩ := h
  obtain ⟨C,hC,h₈⟩ := hd.increment_moments ht (by decide : 0 < 8)
  have h₁ (ℓ : ℕ) (a : ℤ) : NormBound P (segment a ℓ) 8 (C*√(ℓ:ℝ)) := by
    simpa [segment] using h₈ a (a+ℓ) ℓ (by omega)
  have h₂ (ℓ : ℕ) (a : ℤ) : NormBound P (segment a ℓ ^ 2) 2 (C^2*ℓ) := by
    have hh := ((h₁ ℓ a).down (by norm_num : (4:ENNReal) ≤ 8)).sq
    rw [mul_pow,sq_sqrt (by positivity)] at hh
    exact hh
  let K := 2*C^4+4*(C^6+M)
  refine ⟨ν/3,K,by positivity,by unfold K; positivity,fun ℓ _ a => (h₂ ℓ a).finite,?_,?_⟩
  · intro ℓ _ a b
    apply ((h₂ ℓ a).covariance (h₂ ℓ b)).trans
    exact le_trans (b := 2*C^4*ℓ^2) (by ring_nf; exact le_rfl)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  intro ℓ r hℓ hr a b hab
  let H := (r:ℝ)^(ν/6)*√(ℓ:ℝ)
  have hH : 0 < H := by unfold H; positivity
  have hu : √(ℓ:ℝ) ≤ H := le_mul_of_one_le_left (sqrt_nonneg _)
    (one_le_rpow (by exact_mod_cast hr) (by positivity))
  have hm := h ℓ r hℓ hr a b hab _ (square_test hH hu)
  apply (square_covariance (h₁ ℓ a) (h₁ ℓ b) hH hm).trans
  unfold H K
  rw [square_scale hℓ hr]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (by positivity)) (by positivity)

end Response

end
end KPZ
