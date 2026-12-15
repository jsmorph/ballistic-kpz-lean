module

public import KPZ.CurrentDerivatives.Estimates
public import KPZ.Unpinned.Current

@[expose] public section

namespace KPZ.CurrentDerivatives

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ContDiff
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift ThreeJump Set
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}
  {a c d p q r s t u R L C D M K : ℝ} {i j k m n : ℕ} {x y v z : Slopes}

open scoped Pointwise

def reverseMean (σ : LineLaw) (ν : FieldLaw) (τ : Time) (m : ℕ) (x : Slopes) :=
  ∫ w, Unpinned.reverseGain τ x.1 x.2 w ^ m ∂(σ.prod ν : Measure Pair)

def reverseWindow (τ : Time) (m : ℕ) (R : ℝ) (x : Slopes) (w : Pair) :=
  let f := w.1 + input x
  (sInf ((fun y => f y - fieldAt w.2 0 τ.val τ.property 0 y) '' Icc (-R) R) - f 0)^m

def reverseFinite (σ : LineLaw) (ν : FieldLaw) (τ : Time) (m : ℕ) (R : ℝ) :=
  mean σ ν (reverseWindow τ m R)

theorem reverseMean_eq (h : Normalized σ ν) (τ : Time) (m : ℕ) :
    reverseMean σ ν τ m = conjugate m (fullMean σ ν τ m) := by
  funext x
  have he := ((Unpinned.reverse_current h τ x.1 x.2).comp
    (show Measurable (fun y : ℝ => y^m) by fun_prop)).integral_eq
  refine he.trans ?_
  change (∫ w, (-gain τ (input (-x)) 0 w)^m ∂(σ.prod ν : Measure Pair)) =
    (-1:ℝ)^m * ∫ w, (gain τ (input (-x)) 0 w)^m ∂(σ.prod ν : Measure Pair)
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w => neg_pow _ _)

private theorem reverseWindow_eq (τ : Time) (m : ℕ) (hr : 0 ≤ R) (x : Slopes) (w : Pair) :
    reverseWindow τ m R x w =
      (-1)^m * window τ m R (-x) (Flat.sign (Unpinned.reflect τ w)) := by
  let v := addDrift (input (-x)) (Flat.sign (Unpinned.reflect τ w))
  let f := w.1 + input x
  have hk : v.1 = -f := by
    ext a
    simp [v,f,addDrift,Flat.sign,Unpinned.reflect,input,kink]
    ring
  have hc : Continuous (offer τ v 0) :=
    continuous_offer continuous_const continuous_const continuous_const continuous_id
  have he : (fun y => f y - fieldAt w.2 0 τ.val τ.property 0 y) '' Icc (-R) R =
      -(offer τ v 0 '' Icc (-R) R) := by
    rw [← Set.image_neg_eq_neg,Set.image_image]
    apply Set.image_congr
    intro y _
    rw [offer,hk]
    simp [v,addDrift,Flat.sign,Unpinned.reflect,Unpinned.transpose_at]
    ring
  have ht := csInf_neg ((nonempty_Icc.mpr (neg_le_self hr)).image (offer τ v 0))
    ((isCompact_Icc.image hc).bddAbove)
  change (sInf ((fun y => f y - fieldAt w.2 0 τ.val τ.property 0 y) '' Icc (-R) R) - f 0)^m =
    (-1:ℝ)^m * (sSup (offer τ v 0 '' Icc (-R) R) - v.1 0)^m
  rw [he,ht,hk,ContinuousMap.neg_apply,← mul_pow]
  congr 1
  ring

theorem reverseFinite_eq (h : Normalized σ ν) (τ : Time) (m : ℕ) (hr : 0 ≤ R) :
    reverseFinite σ ν τ m R = conjugate m (finiteMean σ ν τ m R) := by
  have ht : MeasurePreserving (Unpinned.reflect τ) (σ.prod ν : Measure Pair) (σ.prod ν) :=
    (MeasurePreserving.id _).prod (h.field.reversal.comp (h.field.translations 0 τ.val))
  have hm := (Flat.sign_law h.brownian ν).comp ht
  funext x
  change (∫ w, reverseWindow τ m R x w ∂(σ.prod ν : Measure Pair)) =
    (-1:ℝ)^m * (∫ w, window τ m R (-x) w ∂(σ.prod ν : Measure Pair))
  rw [← (Flat.via hm (continuous_window _ _ _ _).measurable).integral_eq,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w => reverseWindow_eq τ m hr x w)

theorem backward (h : Normalized σ ν) (m : ℕ) :
    Estimates m (fun τ => reverseMean σ ν τ m) (fun τ R => reverseFinite σ ν τ m R) := by
  have he := (forward h m).reflected
  refine ⟨fun τ => by rw [reverseMean_eq h]; exact he.smooth τ,
    fun τ R hr => by rw [reverseFinite_eq h _ _ hr]; exact he.finite τ R hr,?_⟩
  intro k A T
  obtain ⟨H,d,hH,hd,hb⟩ := he.bound k A T
  refine ⟨H,d,hH,hd,fun τ ht x hx => ?_⟩
  rw [reverseMean_eq h]
  refine ⟨(hb τ ht x hx).1,fun R hR => ?_⟩
  rw [reverseFinite_eq h _ _ (mul_nonneg hR (canonicalWidth_pos τ).le)]
  exact (hb τ ht x hx).2 R hR

theorem derivatives {W A : ℝ≥0 → ℝ} (h : JointLimit ν W A) (hb : Brownian.Law σ 2) (m : ℕ) :
    Estimates m (fun τ => fullMean σ ν τ m) (fun τ R => finiteMean σ ν τ m R) ∧
    Estimates m (fun τ => reverseMean σ ν τ m) (fun τ R => reverseFinite σ ν τ m R) := by
  have hn := (ThreeJump.limit_assumptions h hb).1
  exact ⟨forward hn m, backward hn m⟩

end
end KPZ.CurrentDerivatives
