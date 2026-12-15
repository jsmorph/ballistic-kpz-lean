module

public import KPZ.RoadLower.Later

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open Penalty Road Separation
open scoped Witness Classical

variable {a : PriceScales} {Λ n i j k m t J : ℕ} {w X : ℕ → ℝ} {N : ℕ → ℕ}
  {α u D c K δ b q A H S P : ℝ}

theorem group_minimum (hD : 0 < D) (hS : 0 < S) (hb : 0 < b)
    (hn : 0 < n) (hu : 0 < u) :
    ∃ k : ℕ, 0 < k ∧ D*S*b ≤ ↑(k*n:ℕ)*u ∧
      ((↑(k*n:ℕ):ℝ)-n)*u ≤ D*S*b := by
  let k := ⌈D*S*b/(n*u)⌉₊
  have h : 0 < (n:ℝ)*u := by positivity
  refine ⟨k,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · rw [Nat.cast_mul,mul_assoc (k:ℝ)]
    exact (div_le_iff₀ h).mp (Nat.le_ceil _)
  have h₁ : (k:ℝ)-1 ≤ D*S*b/(n*u) :=
    (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))).le
  rw [Nat.cast_mul]
  linarith only [(le_div_iff₀ h).mp h₁]

theorem group_size (hS : 2 ≤ S) (hD : D ≤ S) (hD' : 0 < D) (hA : A ≤ S)
    (hu : 0 < u) (hb' : b ≤ 1)
    (hq : 1 ≤ S^3*q) (hx : 1 ≤ S^4*u) (hn : 0 ≤ H)
    (hcost : q*H ≤ A*√(b/u)) (hg : (K-H)*u ≤ D*S*b) :
    K ≤ S^10 := by
  have hs : 1 ≤ S := by linarith
  have hs' := zero_lt_one.trans_le hs
  have h₁ : √(b/u) ≤ S^2 := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,(div_le_iff₀ hu).mpr (by linarith only [hb',hx])⟩
  have h₂ : q*H ≤ S*S^2 := hcost.trans (mul_le_mul hA h₁ (sqrt_nonneg _) hs'.le)
  have h₃ : H ≤ S^6 := by
    linarith only [mul_le_mul_of_nonneg_right hq hn,mul_le_mul_of_nonneg_left h₂
      (by positivity : 0 ≤ S^3)]
  have h₄ : (K-H)*u ≤ S^2 := by
    refine hg.trans ((mul_le_of_le_one_right (by positivity) hb').trans ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hD hs'.le
  have h₅ : K-H ≤ S^6 := by
    apply le_of_mul_le_mul_right _ hu
    linarith only [h₄,mul_le_mul_of_nonneg_left hx (sq_nonneg S)]
  linarith only [h₃,h₅,mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ S^6),
    pow_le_pow_right₀ hs (by decide : 7 ≤ 10)]

theorem group_rate (hδ : 0 < δ) (hc : 0 < c) (hD : 0 < D)
    (hP : 0 < P) (hq : 0 < q) (hb : 0 < b) (hu : 0 < u)
    (hl : δ*b*q ≤ P*u) (hs : q ≤ δ*(c/(2*D))^2*P) :
    q*√(b/u) ≤ c/(2*D)*P := by
  have h₁ : δ*q*(√(b/u))^2 ≤ P := by
    rw [sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ hu]
    linarith only [hl]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hδ
  linarith only [mul_le_mul_of_nonneg_left h₁ hq.le,mul_le_mul_of_nonneg_right hs hP.le]

theorem group_shortfall (hD : 0 < D) (hS : 0 < S) (hq : 0 < q) (hb : 0 < b) (hu : 0 < u)
    (hs : q*√(b/u) ≤ c/(2*D)*(A/S))
    (hg : (K-H)*u ≤ D*S*b) (hcost : c*A*√(b/u) ≤ q*K) :
    c/2*A*√(b/u) ≤ q*H := by
  have h₁ : (q*√(b/u))*(D*S*√(b/u)*u) = q*D*S*b := by
    have he : √(b/u)^2*u = b := by rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hu.ne']
    linarith only [congrArg (fun x => q*D*S*x) he]
  have h₂ : c/(2*D)*(A/S)*(D*S*√(b/u)*u) = c/2*A*√(b/u)*u := by field_simp
  have h₃ := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ D*S*√(b/u)*u)
  rw [h₁,h₂] at h₃
  apply le_of_mul_le_mul_right _ hu
  linarith only [h₃,mul_le_mul_of_nonneg_left hg hq.le,mul_le_mul_of_nonneg_right hcost hu.le]

end
end KPZ.RoadLower
