module

public import KPZ.CurrentDerivatives.Local

@[expose] public section

namespace KPZ.CurrentDerivatives

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal ContDiff
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift ThreeJump Set
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}
  {a b c d p q r s t u R L C D M K : ℝ} {i j k m n : ℕ} {x y v z : Slopes}

def input (x : Slopes) : Line := kink x.1 x.2 0

def value (τ : Time) (m : ℕ) (x : Slopes) (w : Pair) := gain τ (input x) 0 w ^ m

def window (τ : Time) (m : ℕ) (R : ℝ) (x : Slopes) (w : Pair) :=
  let v := addDrift (input x) w
  (sSup (offer τ v 0 '' Icc (-R) R) - v.1 0)^m

@[fun_prop] theorem measurable_value (τ : Time) (m : ℕ) (x : Slopes) :
    Measurable (value τ m x) := (measurable_gain _ _ _).pow_const _

@[fun_prop] theorem continuous_window (τ : Time) (m : ℕ) (R : ℝ) (x : Slopes) :
    Continuous (window τ m R x) := by
  unfold window
  apply Continuous.pow
  apply Continuous.sub
  · apply IsCompact.continuous_sSup (f := fun w y => offer τ (addDrift (input x) w) 0 y)
      isCompact_Icc
    exact continuous_offer continuous_const
      ((continuous_addDrift _).comp continuous_fst) continuous_const continuous_snd
  fun_prop

private theorem ramp (hL : 0 ≤ L) (x : Slopes) {a : ℝ} (ha : a ∈ Icc (-L) L) :
    Jump.slope (-L) 0 L x.1 x.2 a = input x a := by
  simp only [Jump.slope,ContinuousMap.add_apply,segment_apply,input,kink,
    ContinuousMap.coe_mk,max_eq_left ha.1,max_eq_left (neg_nonpos.mpr hL),min_self,
    max_self,min_eq_left hL,sub_zero]
  rw [min_eq_left (max_le ha.2 hL)]

theorem window_local (τ : Time) (m : ℕ) (hR : 0 ≤ R) (hr : R ≤ L) :
    Local L (window τ m R) := by
  refine ⟨fun x => (continuous_window τ m R x).measurable,fun x y w => ?_⟩
  let f := Jump.slope (-L) 0 L y.1 y.2
  have he (a : ℝ) (ha : a ∈ Icc (-R) R) :
      (addDrift (input (x+y)) w).1 a = (addDrift (input x) (addDrift f w)).1 a := by
    have hf : f a = input y a := ramp (hR.trans hr) y
      ⟨(neg_le_neg hr).trans ha.1,ha.2.trans hr⟩
    simp only [addDrift,ContinuousMap.add_apply,hf,input,kink,ContinuousMap.coe_mk,
      Prod.fst_add,Prod.snd_add]
    ring
  have hh : (offer τ (addDrift (input (x+y)) w) 0 '' Icc (-R) R) =
      offer τ (addDrift (input x) (addDrift f w)) 0 '' Icc (-R) R := by
    apply image_congr
    intro a ha
    exact congrArg (· + fieldAt w.2 0 τ.val τ.property a 0) (he a ha)
  unfold window
  dsimp only
  rw [hh,he 0 ⟨neg_nonpos.mpr hR,hR⟩]

theorem window_exact (h : Bound canonicalHeight canonicalWidth C p τ u (addDrift (input x) w) 0)
    (hr : C*u^p*canonicalWidth τ ≤ R) (m : ℕ) : window τ m R x w = value τ m x w := by
  obtain ⟨⟨a,ha⟩,hu⟩ := h.stable.maximizes 0
  have hr' : |a| ≤ R := by simpa using (h.optimizer ha).trans hr
  have he : IsGreatest (offer τ (addDrift (input x) w) 0 '' Icc (-R) R)
      (Profiles.evolve τ (addDrift (input x) w) 0) :=
    ⟨⟨a,abs_le.mp hr',ha⟩,fun _ hx => hu (image_subset_range _ _ hx)⟩
  simp only [window,he.csSup_eq]
  rfl

end
end KPZ.CurrentDerivatives
