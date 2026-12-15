module

public import KPZ.Reference.Translated

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}

def side (K : ℝ) (q : Icc (-K) K × Icc (0:ℝ) 1) : R4up :=
  ⟨(q.2.val,q.1.val,q.2.val,K+1),q.1.property.2.trans_lt (lt_add_one _)⟩

theorem side_bound (hQ : Laws.Invariants Q) (h₂ : CompactSecond Q) (K : ℝ) :
    ∀ᵐ F ∂(Q : Measure Passage), ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (-K) K, ∀ y : ℝ,
      ∀ ht : t < K+1, |fieldAt F t (K+1) ht y y| ≤ B*(2+|y|) := by
  have hc : Continuous (side K) := by unfold side; fun_prop
  filter_upwards [translated hQ h₂ (isCompact_range hc)] with F hF
  obtain ⟨B,hB,h⟩ := hF
  refine ⟨B,hB,fun t ht y hty => ?_⟩
  let j := ⌊y⌋
  have hu : y-j ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _),(sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩
  have ha := h j _ (mem_range_self (f := side K) (⟨t,ht⟩,⟨y-j,hu⟩))
  simp only [side,shiftField,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    sub_add_cancel,add_zero] at ha
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ hB)
  have hj' := abs_sub_abs_le_abs_sub (j:ℝ) y
  rw [abs_sub_comm,abs_of_nonneg hu.1] at hj'
  linarith only [hu.2,hj']

theorem pad (hQ : Laws.Invariants Q) (h₂ : CompactSecond Q)
    (hs : ∀ᵐ F ∂(Q : Measure Passage), Superadditive F) (K : ℝ) :
    ∀ᵐ F ∂(Q : Measure Passage), ∃ B : ℝ, 0 ≤ B ∧
      ∀ s t : ℝ, -K ≤ s → ∀ h : s < t, t ≤ K → ∀ x y : ℝ,
      ∀ ht : -(K+1) < K+1,
        fieldAt F s t h x y ≤
          fieldAt F (-(K+1)) (K+1) ht x y + B*(4+|x|+|y|) := by
  filter_upwards [side_bound hQ h₂ K,hQ.reversal.quasiMeasurePreserving.ae (side_bound hQ h₂ K),
    hs] with F hu hl hg
  obtain ⟨B,hB,hb⟩ := hu
  obtain ⟨A,hA,ha⟩ := hl
  refine ⟨A+B,by positivity,fun s t hs h ht x y hst => ?_⟩
  have h₁ : -(K+1) < s := by linarith
  have h₂ := ht.trans_lt (lt_add_one K)
  have hu := (abs_le.mp (hb t ⟨hs.trans h.le,ht⟩ y h₂)).1
  have hl := (abs_le.mp (ha (-s) ⟨by linarith,by linarith⟩ x (by linarith))).1
  simp only [Laws.reverseField,Laws.invert,fieldAt,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,neg_neg] at hl
  have hh := hg _ _ _ h₁ h x x y
  have hh' := hg _ _ _ (h₁.trans h) h₂ x y y
  unfold fieldAt at *
  nlinarith only [hu,hl,hh,hh',hA,hB,
    mul_nonneg hA (abs_nonneg y),mul_nonneg hB (abs_nonneg x)]

end
end KPZ.Reference
