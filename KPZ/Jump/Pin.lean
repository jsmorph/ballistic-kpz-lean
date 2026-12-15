module

public import KPZ.Spatial.Basic

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}

def clamp (a b x : ℝ) := min (max x a) b

def pin (a b : ℝ) (f : Line) : Line :=
  ⟨fun x => f (clamp a b x) - f a,by unfold clamp;fun_prop⟩

theorem pin_apply (a b : ℝ) (f : Line) (x : ℝ) :
    pin a b f x = f (clamp a b x)-f a := rfl

@[fun_prop] theorem measurable_pin (a b : ℝ) : Measurable (pin a b) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    (continuous_eval_const _).measurable.sub (continuous_eval_const _).measurable

theorem clamp_mem (hab : a ≤ b) (x : ℝ) : clamp a b x ∈ Icc a b :=
  ⟨le_min (le_max_right _ _) hab,min_le_right _ _⟩

theorem pin_inside (hx : x ∈ Icc a b) (f : Line) : pin a b f x = f x - f a := by
  rw [pin_apply,clamp,max_eq_left hx.1,min_eq_left hx.2]

theorem pin_eq (hab : a ≤ b) (he : ∀ x ∈ Icc a b, f x - f a = g x - g a) :
    pin a b f = pin a b g := by ext x;exact he _ (clamp_mem hab x)

theorem pin_increment (hab : a ≤ b) (h : ∀ x ∈ Icc a b, f x = g x + c) :
    pin a b f = pin a b g := by
  exact pin_eq hab fun x hx => by rw [h _ hx,h _ (left_mem_Icc.mpr hab),add_sub_add_right_eq_sub]

theorem covariance (h : Brownian.Law σ V) (hab : a ≤ b) (hcd : c ≤ d)
    (hs : b ≤ c ∨ d ≤ a) (x y : ℝ) :
    ProbabilityTheory.covariance (fun f => pin a b f x) (fun f => pin c d f y)
      (σ : Measure Line) = 0 := by
  have hx := clamp_mem hab x
  have hy := clamp_mem hcd y
  have hg := (gap_gaussian h c (clamp c d y)).memLp (by norm_num : (2:ℝ≥0∞) ≠ ∞)
  apply (covariance_sub_left (Drift.finite h (clamp a b x)) (Drift.finite h a) hg).trans
  rw [gap_cov h hy.1,gap_cov h hy.1]
  rcases hs with h₁|h₁
  · rw [segment_left hy.1 (hx.2.trans h₁),segment_left hy.1 (hab.trans h₁),sub_self]
  rw [segment_right hy.1 (hy.2.trans (h₁.trans hx.1)),segment_right hy.1 (hy.2.trans h₁),sub_self]

theorem independent {ι : Type} (h : Brownian.Law σ V) {a b : ι → ℝ}
    (hab : ∀ i, a i ≤ b i) (hs : Pairwise fun i j => b i ≤ a j ∨ b j ≤ a i) :
    iIndepFun (fun i => pin (a i) (b i)) (σ : Measure Line) := by
  let X := fun (i : ι) (x : ℚ) (f : Line) => pin (a i) (b i) f x
  have hg : IsGaussianProcess (fun (p : (i : ι) × ℚ) => X p.1 p.2) (σ : Measure Line) := by
    apply h.gaussian.of_isGaussianProcess
    rintro ⟨i,x⟩
    let I : Finset ℝ := {clamp (a i) (b i) x,a i}
    let P (y : I) : (I → ℝ) →L[ℝ] ℝ := .proj y
    exact ⟨I,P ⟨clamp (a i) (b i) x,by simp [I]⟩ - P ⟨a i,by simp [I]⟩,fun _ => rfl⟩
  have hi := IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := X) hg
    (fun i x => hg.aemeasurable ⟨i,x⟩)
    (fun i j hij x y => covariance h (hab i) (hab j) (hs hij) x y)
  have he := hi.comp (fun _ => rational_embedding.invFun)
    (fun _ => rational_embedding.measurable_invFun)
  simpa only [Function.comp_def,X,rational_embedding.leftInverse_invFun _] using he

end
end KPZ.Jump
