module

public import KPZ.Fields.AnchorError

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {s t : ℝ≥0} {η ε E : ℝ} {a : ℤ}

def AnchorLower (s t : ℝ≥0) (ε E : ℝ) (ω : Slice) : Prop :=
  ∀ j ∈ startCells t 2, |(anchor s j : ℝ)| ≤ t/2 →
    (1-2*ε) * B t (anchor s j) ≤ Q0 t 0 (anchor s j) ω + E ∧
    (1-2*ε) * B t (anchor s j) ≤ Q0 t (-(anchor s j)) 0 ω + E

theorem anchorLower_measurable (s t : ℝ≥0) (ε E : ℝ) :
    MeasurableSet {ω | AnchorLower s t ε E ω} := by
  simp only [AnchorLower,Set.ofPred_forall,Set.ofPred_and]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_le measurable_const ((measurable_Q0 _ _ _).add measurable_const)).inter
        (measurableSet_le measurable_const ((measurable_Q0 _ _ _).add measurable_const))

private theorem second_endpoint (a : ℤ) (t : ℝ≥0) (b : ℝ) :
    (clocks t).real {ω | b < |Q0 t a 0 ω - B t a|} ≤
      (clocks t).real {ω | b < |Q0 t 0 (-a) ω - B t (-a)|} := by
  have hm : MeasurableSet {ω | b < |Q0 t 0 (-a) ω - B t (-a)|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((measurable_Q0 _ _ _).sub measurable_const))
  apply le_trans _ ((relabel_clocks (Equiv.addRight a) t).measureReal_preimage
    hm.nullMeasurableSet).le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω h
  simpa [Q0_shift,B_even] using h

private def anchorFactor (C : ℝ) := 2*C * ∑' j, cellWeightTail j

private theorem anchorFactor_nonneg (hC : 0 < C) : 0 ≤ anchorFactor C :=
  mul_nonneg (by positivity) (tsum_nonneg cellWeightTail_nonneg)

private theorem anchor_bound {P F : ℝ}
    (hF : F ≤ 2*ε*B t a + E)
    (h : (clocks t).real {ω | F < |Q0 t 0 a ω - B t a|} ≤ P) :
    (clocks t).real {ω | ¬ ((1-2*ε) * B t a ≤ Q0 t 0 a ω + E ∧
      (1-2*ε) * B t a ≤ Q0 t (-a) 0 ω + E)} ≤ 2*P := by
  have h' := second_endpoint (-a) t F
  rw [B_even,neg_neg] at h'
  apply le_trans _ (((measureReal_union_le _ _).trans (add_le_add h (h'.trans h))).trans
    (by linarith : P+P ≤ 2*P))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  by_contra he
  have h₁ := (abs_le.mp (le_of_not_gt (show ¬ F < |Q0 t 0 a ω - B t a|
    from fun hh => he (.inl hh)))).1
  have h₂ := (abs_le.mp (le_of_not_gt (show ¬ F < |Q0 t (-a) 0 ω - B t a|
    from fun hh => he (.inr hh)))).1
  apply hω
  constructor <;> linarith

theorem anchor_lower (hc : CenteredTail) (hη : 0 < η) :
    ∃ C D p δ : ℝ, 0 ≤ C ∧ 0 < D ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ s : ℝ≥0, 0 < s → s ≤ t →
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (clocks t).real {ω | ¬AnchorLower s t ε
          (D * beta t * ((t : ℝ)/s)^η * u^p / ε^3) ω} ≤ C * exp (-u) := by
  obtain ⟨C,p,d,hC,hp,hd,h⟩ := hc.relative
  obtain ⟨D,hD,hE⟩ := anchor_error hC hp hη
  refine ⟨anchorFactor C,D,2*p,min (d/2) (1/2),anchorFactor_nonneg hC,hD,
    by positivity,by positivity,?_⟩
  filter_upwards [h,hE,cellParameter_limit zero_lt_one (by norm_num : (0 : ℝ) < 2) hd]
    with t ht hE hl s hs hst u hu hu' ε hε hε'
  let E := D * beta t * ((t : ℝ)/s)^η * u^(2*p) / ε^3
  let F (j : ℤ) := {ω | |(anchor s j : ℝ)| ≤ t/2 ∧
    ¬ ((1-2*ε) * B t (anchor s j) ≤ Q0 t 0 (anchor s j) ω + E ∧
       (1-2*ε) * B t (anchor s j) ≤ Q0 t (-(anchor s j)) 0 ω + E)}
  have h₁ : {ω | ¬AnchorLower s t ε E ω} ⊆ ⋃ j ∈ startCells t 2, F j := by
    intro ω hω
    by_contra he
    apply hω
    exact fun j hj ha => by_contra fun h' => he
      (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,ha,h'⟩⟩)
  apply (measureReal_mono h₁ (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ j ∈ startCells t 2, 2*C * exp (-u) * cellWeightTail j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_assoc _ (exp (-u)),← cellParameter_exp,mul_assoc]
      by_cases ha : |(anchor s j : ℝ)| ≤ t/2
      · have hh := ht _ (hu.trans (cellParameter_ge _ _))
          ((hl u hu').2 j hj) _ ha ε hε hε'
        refine le_trans ?_ (anchor_bound (ε := ε) (E := E) ?_ hh)
        · exact measureReal_mono (fun _ hw => hw.2) (measure_ne_top _ _)
        · unfold E
          linarith only [hE _ hs hst j ha u ε hu hε hε']
      · simp only [F,ha,false_and,Set.ofPred_false,measureReal_empty]
        positivity
    _ = 2*C * exp (-u) * ∑ j ∈ startCells t 2, cellWeightTail j := by rw [Finset.mul_sum]
    _ ≤ _ := by
      unfold anchorFactor
      rw [mul_right_comm (2*C) (∑' j, cellWeightTail j)]
      exact mul_le_mul_of_nonneg_left (cellWeightTail_summable.sum_le_tsum _
        (fun _ _ => cellWeightTail_nonneg _)) (by positivity)

end
end KPZ.Fields
