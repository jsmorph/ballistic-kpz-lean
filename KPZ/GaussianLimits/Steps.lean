module

public import KPZ.Brownian.Basic

@[expose] public section

namespace KPZ.GaussianLimits

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Profiles Real
variable {σ : LineLaw} {D V : ℝ≥0} {r : ℝ}

def amplitude (V D : ℝ≥0) (r : ℝ) := √((V:ℝ)*r/D)

def node (r : ℝ) (i : ℤ) := (i:ℝ)/r

def steps (V D : ℝ≥0) (r : ℝ) (f : Line) : Response.Heights :=
  fun i => amplitude V D r * (f (node r i) - f (node r (i-1)))

@[fun_prop] theorem measurable_steps (V D : ℝ≥0) (r : ℝ) : Measurable (steps V D r) := by
  unfold steps
  fun_prop

theorem walk_steps (V D : ℝ≥0) (r : ℝ) (f : Line) (i : ℤ) :
    Response.walk i (steps V D r f) = amplitude V D r * (f (node r i) - f 0) := by
  have h (j : ℤ) : Response.walk j (steps V D r f) -
      Response.walk (j-1) (steps V D r f) = steps V D r f j := by
    rw [Response.walk_sub (by omega : j-1 ≤ j)]
    have hI : Finset.Ioc (j-1) j = {j} := by ext; simp; omega
    rw [hI,Finset.sum_singleton]
  induction i using Int.induction_on with
  | zero => simp [node]
  | succ i ih =>
    have he := h ((i:ℤ)+1)
    simp only [add_sub_cancel_right,steps] at he
    linear_combination he + ih
  | pred i ih =>
    have he := h (-(i:ℤ))
    unfold steps at he ih ⊢
    linear_combination ih - he

private theorem gaussian (h : Brownian.Law σ D) (V : ℝ≥0) (r : ℝ) :
    IsGaussianProcess (fun i : ℤ => fun f => steps V D r f i) (σ : Measure Line) := by
  apply h.gaussian.of_isGaussianProcess
  intro i
  let I : Finset ℝ := {node r i,node r (i-1)}
  let P (x : I) : (I → ℝ) →L[ℝ] ℝ := .proj x
  exact ⟨I,amplitude V D r • (P ⟨node r i,by simp [I]⟩ -
    P ⟨node r (i-1),by simp [I]⟩),fun _ => rfl⟩

private theorem cov (h : Brownian.Law σ D) (V : ℝ≥0) (r : ℝ) (i j : ℤ) :
    covariance (fun f => steps V D r f i) (fun f => steps V D r f j) (σ : Measure Line) =
      amplitude V D r ^ 2 * ((D:ℝ)/2 * (|node r i - node r (j-1)| + |node r (i-1) - node r j| -
        |node r i - node r j| - |node r (i-1) - node r (j-1)|)) := by
  have hf (x : ℝ) : MemLp (fun f => f x) 2 (σ : Measure Line) :=
    (h.gaussian.hasGaussianLaw_eval x).memLp (by norm_num)
  have hh (a b c d : ℝ) :
      covariance ((fun f => f a) - fun f => f b) ((fun f => f c) - fun f => f d)
        (σ : Measure Line) = (D:ℝ)/2 * (|a-d|+|b-c|-|a-c|-|b-d|) := by
    rw [covariance_sub_left (hf a) (hf b) ((hf c).sub (hf d)),
      covariance_sub_right (hf a) (hf c) (hf d),covariance_sub_right (hf b) (hf c) (hf d),
      h.cov,h.cov,h.cov,h.cov]
    ring
  unfold steps
  rw [covariance_const_mul_left,covariance_const_mul_right,pow_two,mul_assoc]
  exact congrArg (amplitude V D r * ·) (congrArg (amplitude V D r * ·) (hh _ _ _ _))

private theorem step_law (h : Brownian.Law σ D) (hD : 0 < D) (V : ℝ≥0)
    (hr : 0 < r) (i : ℤ) :
    HasLaw (fun f => steps V D r f i) (gaussianReal 0 V) (σ : Measure Line) := by
  have hg := (gaussian h V r).hasGaussianLaw_eval i
  have hm : (∫ f, steps V D r f i ∂(σ : Measure Line)) = 0 := by
    unfold steps
    rw [integral_const_mul,integral_sub (h.gaussian.hasGaussianLaw_eval _).integrable
      (h.gaussian.hasGaussianLaw_eval _).integrable,h.centered,h.centered,sub_zero,mul_zero]
  have hd := NNReal.coe_pos.mpr hD
  have hv : variance (fun f => steps V D r f i) (σ : Measure Line) = V := by
    have he : node r i - node r (i-1) = 1/r := by unfold node; push_cast; ring
    rw [← covariance_self hg.aemeasurable,cov h,abs_sub_comm (node r (i-1)) (node r i),
      he,abs_of_pos (by positivity : 0 < 1/r),sub_self,sub_self,abs_zero,amplitude,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  refine ⟨hg.aemeasurable,?_⟩
  rw [hg.map_eq_gaussianReal,hv,hm]
  simp

private theorem disjoint_cov (h : Brownian.Law σ D) (V : ℝ≥0) (hr : 0 < r)
    {i j : ℤ} (hij : i < j) :
    covariance (fun f => steps V D r f i) (fun f => steps V D r f j) (σ : Measure Line) = 0 := by
  have hz {a b : ℤ} (ha : a ≤ b) : |node r a - node r b| = -(node r a - node r b) :=
    abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast ha) hr.le))
  rw [cov h,hz (by omega : i ≤ j-1),hz (by omega : i-1 ≤ j),hz hij.le,hz (by omega : i-1 ≤ j-1)]
  ring

theorem steps_law (h : Brownian.Law σ D) (hD : 0 < D) (V : ℝ≥0) (hr : 0 < r) :
    MeasurePreserving (steps V D r) (σ : Measure Line) (Response.walkLaw V) := by
  have hg := gaussian h V r
  have hi : iIndepFun (fun i : ℤ => fun f => steps V D r f i) (σ : Measure Line) := by
    have he := IsGaussianProcess.iIndepFun_of_covariance_eq_zero
      (X := fun (i : ℤ) (_ : Unit) f => steps V D r f i)
      (hg.comp_right Sigma.fst) (fun i _ => hg.aemeasurable i)
    have hz (i j : ℤ) (hij : i ≠ j) (_ _ : Unit) :
        covariance (fun f => steps V D r f i) (fun f => steps V D r f j)
          (σ : Measure Line) = 0 := by
      rcases lt_or_gt_of_ne hij with hl|hl
      · exact disjoint_cov h V hr hl
      · rw [covariance_comm]
        exact disjoint_cov h V hr hl
    exact (he hz).comp (fun _ f => f ()) (fun _ => measurable_pi_apply _)
  refine ⟨measurable_steps V D r,?_⟩
  exact (hi.hasLaw_infinitePi (step_law h hD V hr)
    (measurable_steps V D r).aemeasurable).map_eq

end
end KPZ.GaussianLimits
