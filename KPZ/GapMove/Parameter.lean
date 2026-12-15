module

public import KPZ.GapMove.Estimate

@[expose] public section

namespace KPZ.GapMove

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set Jump Comparison.Endpoint

variable {ν P Q : FieldLaw} {σ : LineLaw} {τ : Time}
  {a b c d e l p q r s t u v x y z g δ ε M B C : ℝ} {i j k L N : ℕ}

def parameter (h : ℝ) := h ^ (-(1:ℝ)/30)

theorem diverges : Tendsto parameter (𝓝[>] 0) atTop :=
  tendsto_rpow_neg_nhdsGT_zero (by norm_num)

variable {h : ℝ}

theorem scaled (hh : 0 < h) : AtScale (parameter h) ⟨h,hh⟩ := by
  unfold AtScale parameter
  rw [← Real.rpow_mul_natCast hh.le]
  norm_num [Real.rpow_neg hh.le]

theorem buffer_eq (hh : 0 < h) : buffer (parameter h) = h ^ ((3:ℝ)/5) := by
  unfold buffer parameter
  rw [← Real.rpow_mul_natCast hh.le,show -(1:ℝ)/30*↑(18:ℕ) = -(3/5:ℝ) by norm_num,
    Real.rpow_neg hh.le,one_div,inv_inv]

theorem polynomial (hh : 0 < h) (ht : 10 ≤ parameter h) (B : ℝ) :
    h^(-B) ≤ (parameter h)^⌈30*B⌉₊ := by
  have he : h^(-B) = parameter h ^ (30*B) := by
    unfold parameter
    rw [← Real.rpow_mul hh.le]
    ring_nf
  rw [he,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)

theorem power_error (hh : 0 < h) (ht : 10 ≤ parameter h) (n : ℝ) :
    10*(1/(parameter h)^(⌈30*n⌉₊+1)) ≤ h^n := by
  have ht₀ : 0 < parameter h := by linarith
  rw [pow_succ]
  calc
    _ ≤ 1/(parameter h)^⌈30*n⌉₊ := by field_simp; exact ht
    _ ≤ 1/(h^(-n)) :=
      one_div_le_one_div_of_le (by positivity) (polynomial hh ht n)
    _ = h^n := by rw [Real.rpow_neg hh.le,one_div,inv_inv]

end
end KPZ.GapMove
