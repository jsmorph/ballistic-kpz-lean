module

public import KPZ.Brownian.Basic

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

variable {σ : LineLaw} {D : ℝ≥0}

def increments (c : ℝ) (t : ℤ → ℝ) (f : Line) : ℤ → ℝ :=
  fun i => c * (f (t i) - f (t (i-1)))

@[fun_prop] theorem measurable_increments (c : ℝ) (t : ℤ → ℝ) :
    Measurable (increments c t) := by unfold increments; fun_prop

private theorem increments_gaussian (h : Brownian.Law σ D) (c : ℝ) (t : ℤ → ℝ) :
    IsGaussianProcess (fun i : ℤ => fun f => increments c t f i) (σ : Measure Line) := by
  apply h.gaussian.of_isGaussianProcess
  intro i
  let I : Finset ℝ := {t i,t (i-1)}
  let P (x : I) : (I → ℝ) →L[ℝ] ℝ := .proj x
  exact ⟨I,c • (P ⟨t i,by simp [I]⟩ -
    P ⟨t (i-1),by simp [I]⟩),fun _ => rfl⟩

private theorem increment_cov (h : Brownian.Law σ D) (c : ℝ) (t : ℤ → ℝ) (i j : ℤ) :
    covariance (fun f => increments c t f i) (fun f => increments c t f j) (σ : Measure Line) =
      c ^ 2 * ((D:ℝ)/2 * (|t i - t (j-1)| + |t (i-1) - t j| -
        |t i - t j| - |t (i-1) - t (j-1)|)) := by
  have hf (x : ℝ) : MemLp (fun f => f x) 2 (σ : Measure Line) :=
    (h.gaussian.hasGaussianLaw_eval x).memLp (by norm_num)
  have hh (a b c d : ℝ) :
      covariance ((fun f => f a) - fun f => f b) ((fun f => f c) - fun f => f d)
        (σ : Measure Line) = (D:ℝ)/2 * (|a-d|+|b-c|-|a-c|-|b-d|) := by
    rw [covariance_sub_left (hf a) (hf b) ((hf c).sub (hf d)),
      covariance_sub_right (hf a) (hf c) (hf d),covariance_sub_right (hf b) (hf c) (hf d),
      h.cov,h.cov,h.cov,h.cov]
    ring
  unfold increments
  rw [covariance_const_mul_left,covariance_const_mul_right,pow_two,mul_assoc]
  exact congrArg (c * ·) (congrArg (c * ·) (hh _ _ _ _))

private theorem step_law (h : Law σ D) (c : ℝ) (t : ℤ → ℝ) (ht : Monotone t)
    (i : ℤ) {v : ℝ≥0} (hv : (v:ℝ) = c^2*D*(t i - t (i-1))) :
    HasLaw (fun f => increments c t f i) (gaussianReal 0 v) (σ : Measure Line) := by
  have hg := (increments_gaussian h c t).hasGaussianLaw_eval i
  have hm : (∫ f, increments c t f i ∂(σ : Measure Line)) = 0 := by
    unfold increments
    rw [integral_const_mul,integral_sub (h.gaussian.hasGaussianLaw_eval _).integrable
      (h.gaussian.hasGaussianLaw_eval _).integrable,h.centered,h.centered,sub_zero,mul_zero]
  have he : variance (fun f => increments c t f i) (σ : Measure Line) = v := by
    rw [← covariance_self hg.aemeasurable,increment_cov h,abs_sub_comm (t (i-1)) (t i),
      abs_of_nonneg (sub_nonneg.mpr (ht (by omega : i-1 ≤ i))),sub_self,sub_self,abs_zero,hv]
    ring
  refine ⟨hg.aemeasurable,?_⟩
  rw [hg.map_eq_gaussianReal,he,hm]
  simp

private theorem disjoint_cov (h : Brownian.Law σ D) (c : ℝ) (t : ℤ → ℝ) (ht : Monotone t)
    {i j : ℤ} (hij : i < j) :
    covariance (fun f => increments c t f i) (fun f => increments c t f j) (σ : Measure Line) = 0 := by
  have hz {a b : ℤ} (ha : a ≤ b) : |t a - t b| = -(t a - t b) :=
    abs_of_nonpos (sub_nonpos.mpr (ht ha))
  rw [increment_cov h,hz (by omega : i ≤ j-1),hz (by omega : i-1 ≤ j),hz hij.le,hz (by omega : i-1 ≤ j-1)]
  ring

theorem Law.increments_law (h : Law σ D) (c : ℝ) (t : ℤ → ℝ) (ht : Monotone t)
    (v : ℤ → ℝ≥0) (hv : ∀ i, (v i:ℝ) = c^2*D*(t i-t (i-1))) :
    MeasurePreserving (increments c t) (σ : Measure Line)
      (Measure.infinitePi fun i => gaussianReal 0 (v i)) := by
  have hg := increments_gaussian h c t
  have hi : iIndepFun (fun i : ℤ => fun f => increments c t f i) (σ : Measure Line) := by
    have he := IsGaussianProcess.iIndepFun_of_covariance_eq_zero
      (X := fun (i : ℤ) (_ : Unit) f => increments c t f i)
      (hg.comp_right Sigma.fst) (fun i _ => hg.aemeasurable i)
    have hz (i j : ℤ) (hij : i ≠ j) (_ _ : Unit) :
        covariance (fun f => increments c t f i) (fun f => increments c t f j)
          (σ : Measure Line) = 0 := by
      rcases lt_or_gt_of_ne hij with hl|hl
      · exact disjoint_cov h c t ht hl
      · rw [covariance_comm]
        exact disjoint_cov h c t ht hl
    exact (he hz).comp (fun _ f => f ()) (fun _ => measurable_pi_apply _)
  refine ⟨measurable_increments c t,?_⟩
  exact (hi.hasLaw_infinitePi (fun i => step_law h c t ht i (hv i))
    (measurable_increments c t).aemeasurable).map_eq

end
end KPZ.Brownian
