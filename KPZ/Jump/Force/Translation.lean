module

public import KPZ.Jump.Association.Events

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
open Response (NormBound)

namespace Force

open Flat (form readLine readLine_embedding determine)

theorem linear_variance {ι : Type} [Fintype ι] {X Y : ι → Line → ℝ}
    (σ σ' : LineLaw) (a : ι → ℝ)
    (hx : ∀ i, MemLp (X i) 2 (σ : Measure Line))
    (hy : ∀ i, MemLp (Y i) 2 (σ' : Measure Line))
    (hc : ∀ i j, ProbabilityTheory.covariance (X i) (X j) (σ : Measure Line) =
      ProbabilityTheory.covariance (Y i) (Y j) (σ' : Measure Line)) :
    variance (∑ i, fun w => a i * X i w) (σ : Measure Line) =
    variance (∑ i, fun w => a i * Y i w) (σ' : Measure Line) := by
  have hp (i) := (hx i).const_mul (a i)
  have hq (i) := (hy i).const_mul (a i)
  have h₁ := memLp_finsetSum' Finset.univ (fun i _ => hp i)
  have h₂ := memLp_finsetSum' Finset.univ (fun i _ => hq i)
  rw [← covariance_self h₁.aemeasurable,← covariance_self h₂.aemeasurable,
    covariance_sum_left' (fun i _ => hp i) h₁,covariance_sum_left' (fun i _ => hq i) h₂]
  apply Finset.sum_congr rfl
  intro i _
  rw [covariance_sum_right' (fun i _ => hp i) (hp i),
    covariance_sum_right' (fun i _ => hq i) (hq i)]
  simp_rw [covariance_const_mul_left,covariance_const_mul_right,hc]

theorem translated_gaussian (h : Brownian.Law σ V) (a : ℝ) :
    IsGaussianProcess (fun x : ℝ => fun f : Line => recenter a f x) (σ : Measure Line) := by
  apply h.gaussian.of_isGaussianProcess
  intro x
  let I : Finset ℝ := {x+a,a}
  let P (i : I) : (I → ℝ) →L[ℝ] ℝ := .proj i
  exact ⟨I,P ⟨x+a,by simp [I]⟩ - P ⟨a,by simp [I]⟩,fun _ => rfl⟩

theorem translated_cov (h : Brownian.Law σ V) (a x y : ℝ) :
    ProbabilityTheory.covariance (fun f => recenter a f x) (fun f => recenter a f y)
      (σ : Measure Line) =
    ProbabilityTheory.covariance (fun f => f x) (fun f => f y) (σ : Measure Line) := by
  have hx := Drift.finite h (x+a)
  have hy := Drift.finite h (y+a)
  have ha := Drift.finite h a
  apply (covariance_sub_left hx ha (hy.sub ha)).trans
  rw [covariance_sub_right hx hy ha,covariance_sub_right ha hy ha]
  simp only [h.cov,add_sub_add_right_eq_sub,add_sub_cancel_right,show a-(y+a) = -y by ring,
    sub_self,abs_zero,abs_neg]
  ring

theorem representation (s : Finset ℚ) (L : StrongDual ℝ (s → ℝ)) :
    ∃ d : s → ℝ, ∀ u : Line → Line, form s L ∘ u =
      ∑ i, fun f => d i * u f (i.val:ℝ) := by
  classical
  let v (i j : s) : ℝ := if i = j then 1 else 0
  refine ⟨fun i => L (v i),fun u => ?_⟩
  funext f
  have hv : s.restrict (readLine (u f)) = ∑ i : s, u f (i.val:ℝ) • v i := by
    ext i
    simp [Finset.sum_apply,v,readLine]
  rw [Function.comp_apply,form,hv,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem translated_form (h : Brownian.Law σ V) (a : ℝ)
    (s : Finset ℚ) (L : StrongDual ℝ (s → ℝ)) :
    (σ : Measure Line).map (form s L ∘ recenter a) = (σ : Measure Line).map (form s L) := by
  have ht := translated_gaussian h a
  let q := fun z : ℚ => (z:ℝ)
  have h₁ : HasGaussianLaw (form s L ∘ recenter a) (σ : Measure Line) :=
    ((ht.comp_right q).hasGaussianLaw s).map L
  have h₂ : HasGaussianLaw (form s L) (σ : Measure Line) :=
    ((h.gaussian.comp_right q).hasGaussianLaw s).map L
  have hc (x : ℝ) : (∫ f, recenter a f x ∂(σ : Measure Line)) = 0 := by
    simp only [recenter,ContinuousMap.coe_mk]
    rw [integral_sub (h.gaussian.hasGaussianLaw_eval _).integrable
      (h.gaussian.hasGaussianLaw_eval _).integrable,h.centered,h.centered,sub_zero]
  rw [h₁.map_eq_gaussianReal,h₂.map_eq_gaussianReal]
  congr 1
  · let X := fun f : Line => s.restrict (readLine (recenter a f))
    let Y := fun f : Line => s.restrict (readLine f)
    have hi : Integrable X (σ : Measure Line) := ((ht.comp_right q).hasGaussianLaw s).integrable
    have hj : Integrable Y (σ : Measure Line) := ((h.gaussian.comp_right q).hasGaussianLaw s).integrable
    change (∫ f, L (X f) ∂(σ : Measure Line)) = ∫ f, L (Y f) ∂(σ : Measure Line)
    rw [L.integral_comp_comm hi,L.integral_comp_comm hj]
    congr 1
    funext i
    let A : (s → ℝ) →L[ℝ] ℝ := .proj i
    exact (A.integral_comp_comm hi).symm.trans
      ((hc _).trans ((h.centered _).symm.trans (A.integral_comp_comm hj)))
  obtain ⟨d,hd⟩ := representation s L
  have hi : form s L = ∑ i : s, fun f => d i * f (i.val:ℝ) := hd id
  rw [hd,hi]
  exact congrArg Real.toNNReal (linear_variance σ σ d
    (fun _ => (ht.hasGaussianLaw_eval _).memLp (by norm_num))
    (fun _ => Drift.finite h _) (fun _ _ => translated_cov h a _ _))

theorem recenter_law (h : Brownian.Law σ V) (a : ℝ) :
    MeasurePreserving (recenter a) (σ : Measure Line) σ := by
  have hm := (continuous_recenter_left a).measurable
  refine ⟨hm,determine readLine_embedding ?_⟩
  intro s L
  change (∫ f, Flat.phase (form s L f) ∂(σ : Measure Line).map (recenter a)) =
    ∫ f, Flat.phase (form s L f) ∂(σ : Measure Line)
  have hm' : Measurable (fun f => Flat.phase (form s L f)) :=
    Flat.continuous_phase.measurable.comp (Flat.measurable_form _ _)
  rw [integral_map hm.aemeasurable hm'.aestronglyMeasurable]
  have ht := translated_form h a s L
  have hi := congrArg (fun μ : Measure ℝ => ∫ x, Flat.phase x ∂μ) ht
  rw [integral_map ((Flat.measurable_form _ _).comp hm).aemeasurable
    Flat.continuous_phase.aestronglyMeasurable,integral_map (Flat.measurable_form _ _).aemeasurable
    Flat.continuous_phase.aestronglyMeasurable] at hi
  exact hi

end Force

end
end KPZ.Jump
