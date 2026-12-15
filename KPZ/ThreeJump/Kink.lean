module

public import KPZ.ThreeJump.Transfer
public import KPZ.Bracket.Control

@[expose] public section

namespace KPZ.ThreeJump

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Jump
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {a b c p q r s x y z u R A B C K : ℝ} {w : Pair}

open Parabola Set

def kink (p q y : ℝ) : Line :=
  ⟨fun x => p * min (x-y) 0 + q * max (x-y) 0,by fun_prop⟩

@[simp] theorem kink_center (p q y : ℝ) : kink p q y y = 0 := by simp [kink]

theorem kink_left (p q : ℝ) (h : x ≤ y) : kink p q y x = p*(x-y) := by
  simp [kink,min_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr h)]

theorem kink_right (p q : ℝ) (h : y ≤ x) : kink p q y x = q*(x-y) := by
  simp [kink,min_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h)]

theorem kink_lip {L : ℝ≥0} (hp : |p| ≤ L) (hq : |q| ≤ L) (y : ℝ) :
    LipschitzWith (L+L) (kink p q y) := by
  have h : LipschitzWith 1 (fun x : ℝ => x-y) := LipschitzWith.of_dist_le_mul
    (fun x z => by simp [Real.dist_eq])
  have h₁ := (linearDrift_lipschitz hp).comp (h.min_const 0)
  have h₂ := (linearDrift_lipschitz hq).comp (h.max_const 0)
  rw [mul_one] at h₁ h₂
  exact h₁.add h₂

theorem kink_localized (hw : Stable τ w) (p q y : ℝ) :
    localized τ (addDrift (kink p q y) w) :=
  hw _ (kink_lip (le_max_left |p| |q| |>.trans (le_coe_toNNReal _))
    (le_max_right |p| |q| |>.trans (le_coe_toNNReal _)) y)

theorem gain_move (hw : Stable τ w) (hm : Stable τ (TiltLaw.move y w)) (p q : ℝ) :
    gain τ (kink p q y) y w = gain τ (kink p q 0) 0 (TiltLaw.move y w) := by
  have ht (x : ℝ) :
      TiltLaw.candidate τ (kink p q 0) 0 (TiltLaw.move y w) x =
        TiltLaw.candidate τ (kink p q y) y w (x+y) := by
    simp [TiltLaw.candidate,offer,TiltLaw.move,recenter,addDrift,shiftField,fieldAt,kink]
    ring
  apply (TiltLaw.best (kink_localized hw p q y) y).unique
  have hh : range (TiltLaw.candidate τ (kink p q y) y w) =
      range (TiltLaw.candidate τ (kink p q 0) 0 (TiltLaw.move y w)) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z-y,by rw [ht,sub_add_cancel]⟩
    rintro ⟨z,rfl⟩
    exact ⟨z+y,(ht z).symm⟩
  rw [hh]
  exact TiltLaw.best (kink_localized hm p q 0) 0

def expectation (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ) (φ : ℝ → ℝ) :=
  ∫ w, φ (gain τ (kink p q 0) 0 w) ∂(σ.prod ν : Measure Pair)

theorem shift_kink (h : Normalized σ ν) (τ : Time) (p q y : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (∫ w, φ (gain τ (kink p q y) y w) ∂(σ.prod ν : Measure Pair)) =
      expectation σ ν τ p q φ := by
  have hm : MeasurePreserving (TiltLaw.move y) (σ.prod ν : Measure Pair) (σ.prod ν) :=
    (Force.recenter_law h.brownian y).prod (h.field.translations y 0)
  refine (integral_congr_ae ?_).trans
    (mean_map hm (hφ.comp (measurable_gain τ (kink p q 0) 0)))
  filter_upwards [Bracket.stable h τ,hm.quasiMeasurePreserving.ae (Bracket.stable h τ)]
    with w hw ht
  exact congrArg φ (gain_move hw ht p q)

def left (p q : ℝ) : Fin 3 → ℝ := ![0,p,q]

def right (p q : ℝ) : Fin 3 → ℝ := ![p,q,0]

theorem slope_agrees (hR : 0 ≤ R) (p q : ℝ) (i : Fin 3)
    (hy : y = ![-R,0,R] i) (hx : |x-y| ≤ R) :
    slope (-R) 0 R p q x - slope (-R) 0 R p q y =
      kink (left p q i) (right p q i) y x := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  simp only [Jump.slope,ContinuousMap.add_apply,add_sub_add_comm]
  have hn := neg_nonpos.mpr hR
  fin_cases i <;> simp [left,right] at hy ⊢ <;> subst y
  · have hm : x ≤ 0 := by linarith
    rw [segment_left hR hm,segment_left hR hn,sub_self,add_zero]
    rcases le_total x (-R) with h|h
    · rw [segment_left hn h,kink_left _ _ h,zero_mul,sub_self]
    rw [kink_right _ _ h,segment_gap (mem_Icc.mpr ⟨h,hm⟩) (left_mem_Icc.mpr hn)]
  · rcases le_total x 0 with h|h
    · rw [segment_left hR h,sub_self,add_zero,kink_left _ _ h,
        segment_gap (mem_Icc.mpr ⟨by linarith,h⟩) (right_mem_Icc.mpr hn)]
    rw [segment_right hn h,sub_self,zero_add,kink_right _ _ h,
      segment_gap (mem_Icc.mpr ⟨h,by linarith⟩) (left_mem_Icc.mpr hR)]
  have hm : 0 ≤ x := by linarith
  rw [segment_right hn hm,segment_right hn hR,sub_self,zero_add]
  rcases le_total x R with h|h
  · rw [kink_left _ _ h,segment_gap (mem_Icc.mpr ⟨hm,h⟩) (right_mem_Icc.mpr hR)]
  rw [segment_right hR h,kink_right _ _ h,zero_mul,sub_self]

end
end KPZ.ThreeJump
