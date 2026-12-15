module

public import KPZ.ThreeJump.Factor

@[expose] public section

namespace KPZ.ThreeJump

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Jump
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {a b c p q r s x y z u R A B C K : ℝ} {w : Pair}

def cap (n : ℕ) (a x : ℝ) := exp (min (a*x) n)

def remainder (n : ℕ) (a x : ℝ) := exp (min (a*x) n - a*x)

theorem cap_test (n : ℕ) (a : ℝ) : Jump.Test (exp n) (cap n a) := by
  refine ⟨((measurable_const.mul measurable_id).min measurable_const).exp,fun x => ?_⟩
  rw [cap,abs_of_pos (exp_pos _)]
  exact exp_monotone (min_le_right _ _)

theorem remainder_test (n : ℕ) (a : ℝ) : Jump.Test 1 (remainder n a) := by
  refine ⟨by unfold remainder; fun_prop,fun x => ?_⟩
  rw [remainder,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact sub_nonpos.mpr (min_le_left _ _)

theorem cap_eq (n : ℕ) (a x : ℝ) : cap n a x = exp (a*x) * remainder n a x := by
  rw [cap,remainder,← exp_add,add_sub_cancel]

def capped (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ) (n : ℕ) :=
  expectation σ ν τ p q (cap n ((p-q)/2))

def residual (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ) (n : ℕ) :=
  expectation σ ν τ (-p) (-q) (remainder n ((p-q)/2))

private theorem three_test {f g h : ℝ → ℝ}
    (hf : Jump.Test A f) (hg : Jump.Test B g) (hh : Jump.Test A h) :
    ∀ i : Fin 3, Jump.Test (max A B) (![f,g,h] i) := by
  intro i
  fin_cases i
  · exact ⟨hf.measurable,fun _ => (hf.bound _).trans (le_max_left _ _)⟩
  · exact ⟨hg.measurable,fun _ => (hg.bound _).trans (le_max_right _ _)⟩
  exact ⟨hh.measurable,fun _ => (hh.bound _).trans (le_max_left _ _)⟩

theorem tested_balance (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ) (n : ℕ)
    {f g : ℝ → ℝ} (hf : Jump.Test A f) (hg : Jump.Test B g)
    (he : ∀ x, f x = exp ((p-q)/2*x) * g x) :
    capped σ ν τ 0 p n * expectation σ ν τ p q f * capped σ ν τ q 0 n =
      residual σ ν τ 0 p n * expectation σ ν τ (-p) (-q) g * residual σ ν τ q 0 n := by
  let φ : Tests := ![cap n (-p/2),f,cap n (q/2)]
  let ψ : Tests := ![remainder n (-p/2),g,remainder n (q/2)]
  have hφ (i) : Jump.Test (max (exp n) A) (φ i) :=
    three_test (cap_test n _) hf (cap_test n _) i
  have hψ (i) : Jump.Test (max 1 B) (ψ i) :=
    three_test (remainder_test n _) hg (remainder_test n _) i
  have h₁ := factor h hs τ p q
    ((one_le_exp_iff.mpr (Nat.cast_nonneg n)).trans (le_max_left _ _)) hφ
  have h₂ := factor h hs τ (-p) (-q) (le_max_left _ _) hψ
  have ht : ∀ᶠ R in atTop,
      (∫ w, product τ (-R) 0 R p q φ w ∂(σ.prod ν : Measure Pair)) =
        ∫ w, product τ (-R) 0 R (-p) (-q) ψ w ∂(σ.prod ν : Measure Pair) := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    apply transfer h.brownian ha τ (neg_neg_of_pos hR) hR p q
      (fun i => (hφ i).measurable) (fun i => (hψ i).measurable)
    intro i
    fin_cases i
    · exact cap_eq n _
    · exact he
    exact cap_eq n _
  simpa [Fin.prod_univ_three,capped,residual,left,right,φ,ψ] using
    tendsto_nhds_unique (h₁.congr' ht) h₂

theorem balance (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ) (n : ℕ) :
    capped σ ν τ 0 p n * capped σ ν τ p q n * capped σ ν τ q 0 n =
      residual σ ν τ 0 p n * residual σ ν τ p q n * residual σ ν τ q 0 n :=
  tested_balance h hs ha τ p q n (cap_test n _) (remainder_test n _) (cap_eq n _)

theorem capped_pos (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ) (n : ℕ) :
    0 < capped σ ν τ p q n := by
  have hf := (cap_test n ((p-q)/2)).comp (measurable_gain τ (kink p q 0) 0)
  refine (integral_pos_iff_support_of_nonneg
    (fun _ => (exp_pos _).le) (hf.integrable (σ.prod ν : Measure Pair))).mpr ?_
  simp [Function.support,exp_ne_zero]

theorem capped_le (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ) (n : ℕ) :
    capped σ ν τ p q 0 ≤ capped σ ν τ p q n := by
  have hf (k : ℕ) := ((cap_test k ((p-q)/2)).comp
    (measurable_gain τ (kink p q 0) 0)).integrable (σ.prod ν : Measure Pair)
  exact integral_mono (hf 0) (hf n) (fun _ => exp_monotone
    (min_le_min le_rfl (by simp)))

private theorem residual_bound (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ) (n : ℕ) :
    |residual σ ν τ p q n| ≤ 1 :=
  ((remainder_test n ((p-q)/2)).comp (measurable_gain τ (kink (-p) (-q) 0) 0)).mean _

theorem capped_bound (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ) (n : ℕ) :
    capped σ ν τ p q n ≤ 1 / (capped σ ν τ 0 p 0 * capped σ ν τ q 0 0) := by
  rw [le_div_iff₀ (mul_pos (capped_pos ..) (capped_pos ..)),← mul_assoc,mul_comm _ (capped _ _ _ 0 p 0)]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (capped_le σ ν τ 0 p n)
    (capped_pos ..).le) (capped_le σ ν τ q 0 n) (capped_pos ..).le
    (mul_pos (capped_pos ..) (capped_pos ..)).le) ?_
  rw [balance h hs ha]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul]
  apply le_trans _ (show (1:ℝ)*1*1 ≤ 1 by norm_num)
  gcongr <;> exact residual_bound ..

end
end KPZ.ThreeJump
