module

public import KPZ.Fields.Anchor

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {L s t : ℝ≥0} {ε E A : ℝ} {x y z : ℤ} {ω : Slice}

def AboveLower (t : ℝ≥0) (z : ℤ) (ε E q : ℝ) : Prop :=
  ∃ a : ℤ, z ≤ a ∧ |(a : ℝ)| ≤ t/2 ∧ (1-2*ε)*B t a ≤ q+E

def BridgeLower (L t : ℝ≥0) (ε E : ℝ) (ω : Slice) : Prop :=
  ∀ z : ℤ, |(z : ℝ)| ≤ L/4 →
    (passageScore 0 z ω = ⊥ ∨ AboveLower t z ε E (Q0 L 0 z ω)) ∧
    (passageScore (-z) 0 ω = ⊥ ∨ AboveLower t z ε E (Q0 L (-z) 0 ω))

private theorem above_lower_measurable {f : Slice → ℝ} (hf : Measurable f) :
    MeasurableSet {ω | AboveLower t z ε E (f ω)} := by
  simp only [AboveLower,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun _ => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (measurableSet_le measurable_const (hf.add measurable_const)))

theorem bridge_lower_measurable (L t : ℝ≥0) (ε E : ℝ) :
    MeasurableSet {ω | BridgeLower L t ε E ω} := by
  simp only [BridgeLower,Set.ofPred_forall,Set.ofPred_or,Set.ofPred_and]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    ((measurable_unreachable _ _).union (above_lower_measurable (measurable_Q0 _ _ _))).inter
      ((measurable_unreachable _ _).union (above_lower_measurable (measurable_Q0 _ _ _)))

theorem affordable_of_reachable (t : ℝ≥0) (h : passageScore x y ω ≠ ⊥) :
    Affordable t x y (Q0 t x y ω) ω := by
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp h
  exact ⟨k,hk.symm,by rw [Q0,score0_eq hk.symm]⟩

theorem bridge_lower (hs : 0 < s) (hst : 4*s ≤ L+s) (hb : Bridges s A) (ε E : ℝ) :
    (clocks L).real {ω | ¬BridgeLower L (L+s) ε (E+A) ω} ≤
      4 * (clocks (L+s)).real {ω | ¬AnchorLower s (L+s) ε E ω} := by
  let F := {ω | ¬AnchorLower s (L+s) ε E ω}
  have hF : MeasurableSet F := (anchorLower_measurable _ _ _ _).compl
  have h₁ := join_clocks L s
  have h₂ : MeasurePreserving (join ∘ Prod.swap) ((clocks L).prod (clocks s)) (clocks (L+s)) := by
    rw [add_comm L s]
    exact (join_clocks s L).comp Measure.measurePreserving_swap
  let G := join ⁻¹' F ∪ (join ∘ Prod.swap) ⁻¹' F
  have hG : MeasurableSet G := (hF.preimage h₁.measurable).union (hF.preimage h₂.measurable)
  have hg : ((clocks L).prod (clocks s)).real G ≤
      (clocks (L+s)).real F + (clocks (L+s)).real F :=
    (measureReal_union_le _ _).trans_eq (congrArg₂ (· + ·)
      (h₁.measureReal_preimage hF.nullMeasurableSet)
      (h₂.measureReal_preimage hF.nullMeasurableSet))
  refine le_trans (bridge_section (bridge_lower_measurable _ _ _ _).compl hG ?_)
    ((mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold F; ring))
  filter_upwards [clocks_consistent L,
    Measure.ae_ae_of_ae_prod (h₁.quasiMeasurePreserving.ae (finite_depth _)),
    Measure.ae_ae_of_ae_prod (h₂.quasiMeasurePreserving.ae (finite_depth _))] with ω hω hd hd'
  intro h
  change ¬BridgeLower _ _ _ _ _ at h
  unfold BridgeLower at h
  obtain ⟨z,hz⟩ := not_forall.mp h
  obtain ⟨hz,hz'⟩ := not_imp.mp hz
  obtain ⟨j,hj,hja,hb',hjt⟩ := anchor_above hs hst z (hz.trans
    (div_le_div_of_nonneg_right (by simp : (L : ℝ) ≤ ↑(L+s)) (by norm_num)))
  rcases not_and_or.mp hz' with hf|hf
  · refine (hb z (anchor s j) hb').trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae ?_))
    have ha := affordable_of_reachable L (show passageScore 0 z ω ≠ ⊥ from fun h => hf (.inl h))
    filter_upwards [clocks_consistent s,hd] with η hη hdη
    intro hη'
    left
    intro h₀
    have hq := (ha.append hη' hω hη (hdη 0)).le
    have h₃ := (h₀ j hj hjt).1
    exact hf (.inr ⟨_,hja,hjt,by linarith only [h₃,hq]⟩)
  · refine (hb (-(anchor s j)) (-z) (by rwa [Int.cast_neg,Int.cast_neg,neg_sub_neg])).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    have ha := affordable_of_reachable L (show passageScore (-z) 0 ω ≠ ⊥ from fun h => hf (.inl h))
    filter_upwards [clocks_consistent s,hd'] with η hη hdη
    intro hη'
    right
    intro h₀
    have hq := (Affordable.append hη' ha hη hω (hdη _)).le
    rw [add_comm s L] at hq
    have h₃ := (h₀ j hj hjt).2
    simp only [Function.comp_apply,Prod.swap_prod_mk] at h₃
    exact hf (.inr ⟨_,hja,hjt,by linarith only [h₃,hq]⟩)

end
end KPZ.Fields
