module

public import KPZ.Response.SquareDecay

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

variable {P : Measure Heights} {V : ℝ≥0} {ν K γ : ℝ} {m ℓ r : ℕ}

private theorem far_grid {i j : ℕ} (a : ℤ) (ℓ : ℕ) (h : i+r+1 ≤ j) :
    gridPoint a ℓ i + ℓ + (r*ℓ:ℕ) ≤ gridPoint a ℓ j := by
  have he := gridPoint_mono a ℓ h
  rwa [gridPoint_succ,show gridPoint a ℓ (i+r) =
    gridPoint a ℓ i + (r*ℓ:ℕ) by simp [gridPoint,add_mul,add_assoc],add_right_comm] at he

private theorem row_card {i : ℕ} (hm : 0 < m) :
    (↑((Finset.range m).filter (fun j => ¬ (i+⌈√(m:ℝ)⌉₊+1 ≤ j ∨ j+⌈√(m:ℝ)⌉₊+1 ≤ i))).card:ℝ)
      ≤ 5*√(m:ℝ) := by
  let r := ⌈√(m:ℝ)⌉₊
  have hh : (Finset.range m).filter (fun j => ¬ (i+r+1 ≤ j ∨ j+r+1 ≤ i)) ⊆
      Finset.Icc (i-r) (i+r) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_Icc]
    omega
  have hc : (Finset.Icc (i-r) (i+r)).card ≤ 2*r+1 := by rw [Nat.card_Icc]; omega
  apply (Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_le_card hh).trans hc)).trans
  have hs : 1 ≤ √(m:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
    exact_mod_cast hm
  push_cast
  unfold r
  linarith [Nat.ceil_lt_add_one (sqrt_nonneg (m:ℝ))]

private theorem row_sum (h : SquareDecay P ν K) (hν : 0 < ν) (hK : 0 < K)
    (hg : γ ≤ 1/4) (hg' : γ ≤ ν/4) (hm : 0 < m) (hℓ : 0 < ℓ) (a : ℤ) (i : ℕ) :
    ∑ j ∈ Finset.range m, squareCov P ℓ (gridPoint a ℓ i) (gridPoint a ℓ j) ≤
      6*K*ℓ^2*m*(m:ℝ)^(-2*γ) := by
  let r := ⌈√(m:ℝ)⌉₊
  let z := gridPoint a ℓ
  let near := fun j => ¬(i+r+1 ≤ j ∨ j+r+1 ≤ i)
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have he : (r:ℝ)^(-ν) ≤ (m:ℝ)^(-2*γ) := by
    apply (rpow_le_rpow_of_nonpos (by positivity : 0 < √(m:ℝ)) (Nat.le_ceil _)
      (neg_nonpos.mpr hν.le)).trans
    rw [sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
    exact rpow_le_rpow_of_exponent_le hm' (by linarith)
  have hs : √(m:ℝ) ≤ m*(m:ℝ)^(-2*γ) := by
    rw [sqrt_eq_rpow,mul_comm,← Real.rpow_add_one (by positivity)]
    exact rpow_le_rpow_of_exponent_le hm' (by linarith)
  have h₁ (j : ℕ) :
      squareCov P ℓ (z i) (z j) ≤
      (if near j then K*ℓ^2 else 0) + K*ℓ^2*(m:ℝ)^(-2*γ) := by
    apply (le_abs_self _).trans
    split
    next => exact (h.close ℓ hℓ _ _).trans (le_add_of_nonneg_right (by positivity))
    next hn =>
      rw [zero_add]
      apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ K*ℓ^2))
      rcases not_not.mp hn with hij|hji
      · exact h.far ℓ r hℓ hr _ _ (far_grid a ℓ hij)
      · rw [squareCov,covariance_comm]
        exact h.far ℓ r hℓ hr _ _ (far_grid a ℓ hji)
  apply (Finset.sum_le_sum (fun j _ => h₁ j)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Finset.card_range]
  have h₂ : (((Finset.range m).filter near).card:ℝ) ≤ 5*(m*(m:ℝ)^(-2*γ)) :=
    (row_card hm).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  exact (add_le_add (mul_le_mul_of_nonneg_right h₂ (by positivity)) le_rfl).trans_eq (by ring)

variable [IsProbabilityMeasure P]

theorem SquareDecay.block_variance (h : SquareDecay P ν K) (hν : 0 < ν) (hK : 0 < K)
    (hg : γ ≤ 1/4) (hg' : γ ≤ ν/4) (hm : 0 < m) (hℓ : 0 < ℓ) (a : ℤ) (V : ℝ≥0) :
    MemLp (blockSquares V ℓ m a) 2 P ∧
    Var[blockSquares V ℓ m a; P] ≤ 6*K*(m*ℓ*(m:ℝ)^(-γ))^2 := by
  let z := gridPoint a ℓ
  let X := fun i => segment (z i) ℓ ^ 2
  let Y := fun i (x : Heights) => X i x - (V:ℝ)*ℓ
  have he : blockSquares V ℓ m a = fun x => ∑ i ∈ Finset.range m, Y i x := by
    funext x
    simp only [blockSquares,squareError,Y,X,z,segment,Pi.pow_apply,gridPoint_succ]
  have hx (i : ℕ) : MemLp (X i) 2 P := h.finite ℓ hℓ _
  have hy (i : ℕ) : MemLp (Y i) 2 P := (hx i).sub (memLp_const _)
  have hh : MemLp (blockSquares V ℓ m a) 2 P := by
    rw [he]
    exact memLp_finsetSum _ (fun i _ => hy i)
  refine ⟨hh,?_⟩
  have hc (i j : ℕ) : covariance (Y i) (Y j) P = squareCov P ℓ (z i) (z j) := by
    unfold Y
    rw [covariance_sub_const_left ((hx i).integrable (by norm_num)),
      covariance_sub_const_right ((hx j).integrable (by norm_num))]
    rfl
  rw [← covariance_self hh.aemeasurable,he,
    covariance_fun_sum_fun_sum' (fun i _ => hy i) (fun i _ => hy i)]
  simp_rw [hc]
  apply (Finset.sum_le_sum (fun i _ => row_sum h hν hK hg hg' hm hℓ a i)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_pow,
    ← Real.rpow_mul_natCast (by positivity)]
  push_cast
  exact le_of_eq (by rw [show -γ*2 = -2*γ by ring]; ring)

end Response

end
end KPZ
