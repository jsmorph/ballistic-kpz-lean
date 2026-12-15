module

public import KPZ.ReferenceShape.Transfer

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}
open ReferenceSpatial ReferenceCompact

variable {l : ℤ} {D R : ℝ} {w : State}
open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics

variable {τ : Time} {Q : FieldLaw} {γ : ProbabilityMeasure Realization} {n : ℕ}

def Rect (τ : Time) (x y u R : ℝ) (F : Passage) :=
  ∀ a ∈ Icc x (x+canonicalWidth τ), ∀ b ∈ Icc y (y+canonicalWidth τ),
    |fieldAt F 0 τ.val τ.property a b + (y-x)^2/τ.val| ≤ 3*slack u R*canonicalHeight τ

theorem rectangle (ha : Approximation Q) (hQ : Laws.Invariants Q)
    (hm : ∀ᵐ F ∂(Q : Measure Passage), Monge F)
    (τ : Time) (hu : 1 ≤ u) (hr : 1 ≤ R)
    (hy : |y-x| + canonicalWidth τ < R*canonicalWidth τ) :
    Except (Q : Measure Passage) (108*exp (-u)) (Rect τ x y u R) := by
  have hw := canonicalWidth_pos τ
  have hx : |y-x| < R*canonicalWidth τ := by linarith
  have hl : |y+canonicalWidth τ-x| < R*canonicalWidth τ := by
    rw [add_sub_right_comm]
    exact lt_of_le_of_lt (abs_add_le _ _) (by rwa [abs_of_pos hw])
  have hh : |y-(x+canonicalWidth τ)| < R*canonicalWidth τ := by
    rw [← sub_sub]
    exact lt_of_le_of_lt (abs_sub _ _) (by rwa [abs_of_pos hw])
  have h₁ := row_limit ha hQ.translations τ hu hr hx hl
  have h₂ := row_limit ha hQ.translations τ hu hr hh
    (by rwa [add_sub_add_right_eq_sub])
  have h₃ := (row_limit ha hQ.translations τ hu hr (x := y) (y := x)
    (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])).pull
      (hQ.reversal.comp (hQ.translations 0 τ.val))
  apply ((h₁.and (h₂.and h₃)).mono (by linarith)).eventually
  filter_upwards [hm] with F hF hf a ha' b hb
  obtain ⟨hp,hq,hr'⟩ := hf
  specialize hr' a ha'
  simp only [Function.comp_apply,Laws.reverseField,shiftField,ContinuousMap.comp_apply,
    Laws.invert,ContinuousMap.coe_mk,fieldAt,add_zero,neg_add_cancel,neg_zero,zero_add] at hr'
  rw [show (x-y)^2 = (y-x)^2 by ring] at hr'
  change |fieldAt F 0 τ.val τ.property a y + (y-x)^2/τ.val| ≤ _ at hr'
  have h₁ := hF 0 τ.val τ.property x a y b ha'.1 hb.1
  have h₂ := hF 0 τ.val τ.property a (x+canonicalWidth τ) y b ha'.2 hb.1
  have he : y ∈ Icc y (y+canonicalWidth τ) := ⟨le_rfl,by linarith⟩
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hp y he)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hq y he)
  obtain ⟨h₇,h₈⟩ := abs_le.mp (hp b hb)
  obtain ⟨h₉,h₁₀⟩ := abs_le.mp (hq b hb)
  obtain ⟨h₁₁,h₁₂⟩ := abs_le.mp hr'
  rw [abs_le]
  constructor
  · linarith only [h₁,h₄,h₇,h₁₁]
  linarith only [h₂,h₅,h₁₀,h₁₂]

end
end KPZ.ReferenceShape
