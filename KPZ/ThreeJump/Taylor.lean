module

public import KPZ.ThreeJump.Tilted
import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

namespace KPZ.ThreeJump

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Jump
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {a b c p q r s x y z u R A B C K : ℝ} {w : Pair}

open Set

def series (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range n, x^k / k.factorial

theorem remainder_le (n : ℕ) (x : ℝ) :
    |exp x - series n x| ≤ |x|^n * (1 + exp x) := by
  cases n with
  | zero => simp [series]
  | succ n =>
    by_cases hx : 0 = x
    · subst x
      simp [series,Finset.sum_range_succ']
    obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hx
      Real.contDiff_exp.contDiffOn
    have ht : series (n+1) x = taylorWithinEval exp n (uIcc 0 x) 0 x := by
      rw [series,taylor_within_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
        Real.contDiff_exp.contDiffAt left_mem_uIcc,iteratedDeriv_eq_iterate,Real.iter_deriv_exp]
      simp [div_eq_inv_mul]
    have hy' : exp y ≤ 1 + exp x := by
      apply (exp_monotone (show y ≤ max 0 x from hy.2.le)).trans
      rcases le_total 0 x with h|h
      · rw [max_eq_right h]; linarith
      rw [max_eq_left h,Real.exp_zero]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [ht,he,iteratedDeriv_eq_iterate,Real.iter_deriv_exp,sub_zero,abs_div,abs_mul,
      abs_of_pos (exp_pos _),abs_pow,mul_comm (exp y)]
    exact (div_le_self (by positivity) (by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.one_le_cast.mpr (Nat.factorial_pos _))).trans
      (mul_le_mul_of_nonneg_left hy' (by positivity))

theorem power_bounds (h : Normalized σ ν) (n : ℕ) (L T : ℝ≥0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : Time, τ.val ≤ T → ∀ p q : ℝ, |p| ≤ L → |q| ≤ L →
      Integrable (fun w => |gain τ (kink p q 0) 0 w|^n) (σ.prod ν : Measure Pair) ∧
      expectation σ ν τ p q (fun x => |x|^n) ≤ (C*canonicalHeight τ)^n := by
  by_cases hn : n = 0
  · exact ⟨1,le_rfl,fun _ _ _ _ _ _ => by simp [hn,expectation]⟩
  obtain ⟨C,hC,hb⟩ := normalized_norms h.bounds (L+L) T (q := n)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by finiteness)
  refine ⟨C,hC,fun τ ht p q hp hq => ?_⟩
  have hu := hb τ ht 0 _ (kink_lip hp hq 0)
  have hi := hu.finite.integrable_norm_pow hn
  have hl := pow_le_pow_left₀ lpNorm_nonneg hu.bound n
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by finiteness)
    hu.finite.aestronglyMeasurable,ENNReal.toReal_natCast] at hl
  simp only [rpow_natCast] at hl
  rw [rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hn] at hl
  simpa only [Real.norm_eq_abs,expectation] using And.intro hi hl

theorem power_integrable (h : Normalized σ ν) (τ : Time) (p q : ℝ) (n : ℕ) :
    Integrable (fun w => gain τ (kink p q 0) 0 w ^ n) (σ.prod ν : Measure Pair) := by
  let L := (max |p| |q|).toNNReal
  have hp : |p| ≤ L := (le_max_left _ _).trans (le_coe_toNNReal _)
  have hq : |q| ≤ L := (le_max_right _ _).trans (le_coe_toNNReal _)
  obtain ⟨_,_,hb⟩ := power_bounds h n L ⟨τ.val,τ.property.le⟩
  apply Integrable.mono' (hb τ le_rfl p q hp hq).1
    ((measurable_gain _ _ _).pow_const _).aestronglyMeasurable
  exact ae_of_all _ fun _ => by rw [Real.norm_eq_abs,abs_pow]

end
end KPZ.ThreeJump
