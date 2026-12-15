module

public import KPZ.Exchange.Basic
public import KPZ.Jump.Fixed.Local
public import KPZ.Jump.Control.Oscillation

@[expose] public section

namespace KPZ.ExchangeLimit

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {P : FieldLaw} {a b c d x y z v p q s t u ε δ C R : ℝ} {w : Pair} {n m : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Jump.Fixed Exchange
open Flat (Double)

def span (n : ℕ) : Time := ⟨(exp (-(n:ℝ)))^3,by change (0:ℝ) < _; positivity⟩

theorem span_height (n : ℕ) : canonicalHeight (span n) = exp (-(n:ℝ)) := by
  apply (pow_left_inj₀ (canonicalHeight_pos _).le (exp_pos _).le (by decide : 3 ≠ 0)).mp
  rw [canonicalHeight_cube]
  rfl

theorem span_width (n : ℕ) : canonicalWidth (span n) = exp (-2*(n:ℝ)) := by
  rw [canonicalWidth_sq,span_height,pow_two,← exp_add]
  congr 1
  ring

theorem span_le_one (n : ℕ) : (span n).val ≤ 1 :=
  pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by simp))

theorem grids (n : ℕ) :
    (Jump.count (exp n) (canonicalWidth (span n)):ℝ) ≤ 4*exp (3*n) := by
  rw [Jump.count,span_width,Nat.cast_add,Nat.cast_one]
  have he : 2*exp n/exp (-2*(n:ℝ)) = 2*exp (3*n) := by
    rw [mul_div_assoc,← exp_sub]
    congr 2
    ring
  rw [he]
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*exp (3*n)),
    Real.one_le_exp_iff.mpr (by positivity : (0:ℝ) ≤ 3*n)]

theorem small (C p : ℝ) :
    Tendsto (fun n : ℕ => C*(4*n:ℝ)^p*canonicalHeight (span n)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 one_pos).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def,neg_one_mul,mul_zero,span_height,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (Nat.cast_nonneg _),mul_assoc] using
    ht.const_mul (C*4^p)

theorem room (C p y : ℝ) : ∀ᶠ n : ℕ in atTop, |y|+C*(n:ℝ)^p ≤ exp n := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 one_pos).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hv := (hu.const_mul |y|).add (ht.const_mul C)
  rw [mul_zero,mul_zero,add_zero] at hv
  filter_upwards [hv.eventually_le_const zero_lt_one] with n hn
  simp only [Function.comp_apply,neg_one_mul,exp_neg] at hn
  rw [← mul_le_mul_iff_left₀ (inv_pos.mpr (exp_pos (n:ℝ))),mul_inv_cancel₀ (exp_pos _).ne']
  convert hn using 1
  ring

theorem eventually_of_except {E : ℕ → Ω → Prop}
    (h : ∀ n : ℕ, 0 < n → Except μ (C*exp (-(n:ℝ))) (E n)) :
    ∀ᵐ w ∂μ, ∀ᶠ n in atTop, E n w := by
  let S n := {w | ¬ E n w}
  have hs : Summable (fun n : ℕ => C*exp (-(n:ℝ))) := summable_exp_neg_nat.mul_left C
  have ht : ∑' n, μ (S n) ≠ ∞ := by
    intro ht
    apply hs.tsum_ofReal_ne_top
    refine top_unique ((ENNReal.tsum_add_one_eq_top ht (measure_ne_top _ _)).ge.trans ?_)
    apply le_trans _ (tsum_comp_le_tsum_of_injective Nat.succ_injective
      (fun n : ℕ => ENNReal.ofReal (C*exp (-(n:ℝ)))))
    apply tsum_le_tsum
    intro n
    have he : μ.real (S (n+1)) ≤ C*exp (-((n+1:ℕ):ℝ)) := h _ (Nat.succ_pos _)
    simpa only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal he
  simpa only [S,mem_ofPred_eq,not_not] using ae_eventually_notMem ht

end
end KPZ.ExchangeLimit
