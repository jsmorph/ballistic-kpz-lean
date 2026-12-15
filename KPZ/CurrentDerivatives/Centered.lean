module

public import KPZ.CurrentDerivatives.Gaussian

@[expose] public section

namespace KPZ.CurrentDerivatives

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal ContDiff
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift ThreeJump Set
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}
  {a b c d p q r s t u R L C D M K : ℝ} {i j k m n : ℕ} {x y v z : Slopes}

open Response (NormBound)

def functional (L : ℝ) (w : Pair) := gradient L w.1

variable {G : Pair → ℝ}

theorem data (h : Brownian.Law σ 2) (hL : 0 < L)
    (hg : NormBound (σ.prod ν : Measure Pair) G 2 C) :
    Laplace.Data (σ.prod ν : Measure Pair) (functional L) G := by
  have hm : MeasurePreserving Prod.fst (σ.prod ν : Measure Pair) σ := measurePreserving_fst
  refine ⟨((continuous_gradient L).comp continuous_fst).aestronglyMeasurable,
    hg.finite.aestronglyMeasurable,fun t ht => ?_⟩
  exact ((norm_bound h ν hL ht).comp hm).finite.integrable_mul hg.finite.norm

theorem transform_bound (h : Brownian.Law σ 2) (hL : 0 < L)
    (hg : NormBound (σ.prod ν : Measure Pair) G 2 C) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (Laplace.transform (σ.prod ν : Measure Pair) (functional L) G) 0‖ ≤
      n.factorial * price 1 * C := by
  have hm : MeasurePreserving Prod.fst (σ.prod ν : Measure Pair) σ := measurePreserving_fst
  have hh := ((norm_bound h ν hL (show (0:ℝ) ≤ 1 by norm_num)).comp hm).mul hg (r := 1)
  rw [mul_assoc]
  apply (data h hL hg).estimate n |>.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hh.mean_abs le_rfl)
    (Nat.cast_nonneg n.factorial))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
    (((hh.finite.integrable le_rfl).abs).const_mul _) (ae_of_all _ fun w => ?_)
  simp only [functional,Pi.mul_apply,Function.comp_apply,abs_mul,abs_of_pos (exp_pos _),
    one_mul,Real.norm_eq_abs,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ (norm_nonneg _) n)

def gaussian (x : Slopes) := exp (-cost x)

theorem gaussian_smooth : ContDiff ℝ ∞ gaussian := by unfold gaussian cost; fun_prop

def centered (σ : LineLaw) (ν : FieldLaw) (L : ℝ) (G : Pair → ℝ) (x : Slopes) :=
  gaussian x * Laplace.transform (σ.prod ν : Measure Pair) (functional L) G x

theorem smooth_centered (h : Brownian.Law σ 2) (hL : 0 < L)
    (hg : NormBound (σ.prod ν : Measure Pair) G 2 C) :
    ContDiff ℝ ∞ (centered σ ν L G) :=
  gaussian_smooth.mul (data h hL hg).smooth

def constant (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), n.choose k * ‖iteratedFDeriv ℝ k gaussian 0‖ *
    ((n-k).factorial * price 1)

theorem constant_nonneg (n : ℕ) : 0 ≤ constant n := by
  unfold constant price
  apply Finset.sum_nonneg
  intro k _
  positivity

theorem centered_bound (h : Brownian.Law σ 2) (hL : 0 < L)
    (hg : NormBound (σ.prod ν : Measure Pair) G 2 C) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (centered σ ν L G) 0‖ ≤ constant n * C := by
  apply (norm_iteratedFDeriv_mul_le gaussian_smooth (data h hL hg).smooth 0
    (n := n) (by simp)).trans
  rw [constant,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [mul_assoc (_ * _)]
  exact mul_le_mul_of_nonneg_left (transform_bound h hL hg (n-k)) (by positivity)

end
end KPZ.CurrentDerivatives
