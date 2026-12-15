module

public import KPZ.Flat.Determine

@[expose] public section

namespace KPZ.Exchange

open MeasureTheory ProbabilityTheory Filter Topology Real
open Flat (phase phase_sum norm_phase)
noncomputable section

variable {n : ℕ} {a d x : Fin n → ℝ} {b δ : ℝ}

def test (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :=
  phase (b+∑ i, a i*x i)

@[fun_prop] theorem continuous_test (a : Fin n → ℝ) :
    Continuous (Function.uncurry (test a)) := by
  unfold Function.uncurry test
  fun_prop

@[simp] theorem norm_test (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    ‖test a b x‖ = 1 := norm_phase _

def linearPart (a : Fin n → ℝ) (b : ℝ) (d x : Fin n → ℝ) :=
  test a b d * (1 + ∑ i, (phase (a i*(x i-d i))-1))

@[fun_prop] theorem continuous_linearPart (a : Fin n → ℝ) (b : ℝ) (d : Fin n → ℝ) :
    Continuous (linearPart a b d) := by
  unfold linearPart
  fun_prop

theorem norm_linearPart (a : Fin n → ℝ) (b : ℝ) (d x : Fin n → ℝ) :
    ‖linearPart a b d x‖ ≤ 1 + n*2 := by
  rw [linearPart,norm_mul,norm_test,one_mul]
  refine (norm_add_le _ _).trans (add_le_add (norm_one.le) ?_)
  apply (norm_sum_le _ _).trans
  rw [show (n:ℝ)*2 = ∑ _ : Fin n, (2:ℝ) by simp]
  exact Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans (by simp; norm_num)

private theorem change (x : ℝ) : ‖phase x - 1‖ ≤ |x| := by
  rw [phase,mul_comm]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)

private theorem second (z : Fin n → ℝ) (I : Finset (Fin n)) :
    ‖phase (∑ i ∈ I, z i) - (1 + ∑ i ∈ I, (phase (z i)-1))‖ ≤
      (∑ i ∈ I, |z i|)^2 := by
  induction I using Finset.induction_on with
  | empty => simp [phase]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi,phase_sum]
    have he (x y c : ℂ) : x*y - (1+(x-1+c)) = (y-(1+c)) + (x-1)*(y-1) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    apply (add_le_add ih
      (mul_le_mul (change (z i)) ((change _).trans (Finset.abs_sum_le_sum_abs _ _))
        (norm_nonneg _) (abs_nonneg _))).trans
    nlinarith [mul_nonneg (abs_nonneg (z i))
      (Finset.sum_nonneg (s := I) (f := fun j => |z j|) (fun _ _ => abs_nonneg _))]

theorem test_linearPart (a : Fin n → ℝ) (b : ℝ)
    (hd : ∀ i, |x i-d i| ≤ δ) :
    ‖test a b x - linearPart a b d x‖ ≤ ((∑ i, |a i|)*δ)^2 := by
  have he : test a b x = test a b d * phase (∑ i, a i*(x i-d i)) := by
    simp only [test,← phase_sum,mul_sub,Finset.sum_sub_distrib]
    congr 1
    ring
  rw [he,linearPart,← mul_sub,norm_mul,norm_test,one_mul]
  refine (second (fun i => a i*(x i-d i)) Finset.univ).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_ 2)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem linearPart_eq (a : Fin n → ℝ) (b : ℝ) (d : Fin n → ℝ)
    {X : Ω → Fin n → ℝ} (hm : Measurable X)
    (h : ∀ i, IdentDistrib (fun ω => X ω i) (fun ω => X ω i) μ ν) :
    (∫ ω, linearPart a b d (X ω) ∂μ) = ∫ ω, linearPart a b d (X ω) ∂ν := by
  let g (i : Fin n) (u : ℝ) := phase (a i*(u-d i))-1
  have hg (i) : Measurable (g i) := by unfold g; fun_prop
  have hi (ρ : Measure Ω) [IsProbabilityMeasure ρ] (i : Fin n) :
      Integrable (fun ω => g i (X ω i)) ρ := by
    apply Integrable.of_bound ((hg i).comp ((measurable_pi_apply i).comp hm)).aestronglyMeasurable 2
    exact ae_of_all _ fun _ => (norm_sub_le _ _).trans (by simp; norm_num)
  have hh (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      (∫ ω, linearPart a b d (X ω) ∂ρ) =
        test a b d * (1+∑ i, ∫ ω, g i (X ω i) ∂ρ) := by
    unfold linearPart
    rw [integral_const_mul,integral_add (integrable_const _)
      (integrable_finsetSum _ fun i _ => hi ρ i),integral_const,
      integral_finsetSum _ (fun i _ => hi ρ i)]
    simp
  rw [hh μ,hh ν]
  exact congrArg (fun c => test a b d * (1+c)) (Finset.sum_congr rfl
    fun i _ => ((h i).comp (hg i)).integral_eq)

end

end KPZ.Exchange
