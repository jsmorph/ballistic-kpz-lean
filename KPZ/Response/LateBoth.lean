module

public import KPZ.Response.LateTouch

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

def pivot (N : ℝ≥0) := N/3 + N/12

/-- On both intervals, the same optimal path meets every near path from zero. -/
def Both (N : ℝ≥0) (A : ℝ) (ξ : Timeline) :=
  ∃ᶠ B : Box in atTop, Touches (N/3) (pivot N) N A ξ B ∧ Touches (pivot N) (N/2) N A ξ B

theorem both_measurable (N : ℝ≥0) (A : ℝ) : MeasurableSet {ξ | Both N A ξ} := by
  simp only [Both,frequently_atTop,Set.ofPred_forall,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun B =>
    (MeasurableSet.const _).inter ((touches_measurable _ _ _ _ B).inter
      (touches_measurable _ _ _ _ B))

variable {N t : ℝ≥0} {n : ℕ} {A E R d q c p r : ℝ}

theorem both_bound (hN : 0 < N) (ht : 0 < t) (hn : (n:ℝ≥0)*t = N/12)
    (hA : 0 ≤ A) (hR : R ≤ d*spatialWidth t/2)
    (hf : Fresh d q c t) (hd : 0 < d) (hq : 0 < q)
    (hs : ∀ b : ℝ≥0, (b:ℝ) ≤ 2*N/3 → process.real {ξ | ¬Scores b N A E ξ} ≤ p)
    (hr : ∀ b : ℝ≥0, (N:ℝ)/3 ≤ b → (b:ℝ) ≤ 2*N/3 →
      process.real {ξ | ¬Close b N A R ξ} ≤ r) :
    process.real {ξ | ¬Both N A ξ} ≤
      2*(n*r + 2*p + exp (q/beta t*(2*E+A) - n*c)) := by
  let F a := exception a N t n A E R (d*spatialWidth t) (q/beta t)
  have hN' := NNReal.coe_pos.mpr hN
  have ha : 0 < N/3 := by positivity
  have hb : 0 < pivot N := by unfold pivot; positivity
  have h₁ : N/3+n*t = pivot N := by rw [hn,pivot]
  have h₂ : pivot N+n*t = N/2 := by
    rw [hn,pivot,← NNReal.coe_inj]
    push_cast
    ring
  have h₃ : N/3+n*t < N := by
    rw [hn,← NNReal.coe_lt_coe]
    push_cast
    linarith only [hN']
  have h₄ : pivot N+n*t < N := by
    rw [h₂]
    exact div_lt_self hN (by norm_num)
  have hz := div_pos hq (beta_pos t)
  rw [two_mul]
  refine eventual_bound (V := fun B => F (N/3) B ∪ F (pivot N) B)
    (Eventually.of_forall fun B => (measureReal_union_le _ _).trans
      (add_le_add (exception_bound ha ht h₃ ?_ ?_ hf hd hq hs hr B)
        (exception_bound hb ht h₄ ?_ ?_ hf hd hq hs hr B))) ?_
  · push_cast; exact le_rfl
  · rw [hn]; push_cast; linarith only [hN']
  · rw [pivot]; push_cast; linarith only [hN']
  · rw [h₂]; push_cast; linarith only [hN']
  filter_upwards [failure (E := E) ha ht h₃ hz hA hR,failure (E := E) hb ht h₄ hz hA hR]
    with ξ h f hξ
  change ¬ Both N A ξ at hξ
  rw [Both,not_frequently] at hξ
  filter_upwards [h,f,hξ] with B hB fB hξB
  rw [h₁] at hB
  rw [h₂] at fB
  exact or_iff_not_imp_left.mpr fun hn => fB fun ht => hξB ⟨of_not_not fun h => hn (hB h),ht⟩

end Late

end Response

end
end KPZ
