module

public import KPZ.Fields.Centered

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {t : ℝ≥0} {j a : ℤ} {ε e p C δ : ℝ}

def PanelCell (t : ℝ≥0) (j : ℤ) (ε e : ℝ) (ω : Slice) : Prop :=
  SmallOn (fun a b => Q0 t a b ω) (cell (cellSize t) j) e ∧
  ∀ a ∈ corners (cellSize t) j, |(a : ℝ)| ≤ t/2 →
    |Q0 t 0 a ω - B t a| ≤ ε*B t a + e/ε ∧
    |Q0 t a 0 ω - B t a| ≤ ε*B t a + e/ε

def PanelCells (t : ℝ≥0) (ε C p u : ℝ) (ω : Slice) : Prop :=
  ∀ j ∈ startCells t 2, PanelCell t j ε (C * beta t * (cellParameter u j)^p) ω

theorem second_endpoint (a : ℤ) (t : ℝ≥0) (b : ℝ) :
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

private theorem panel_cell (j : ℤ) {P : ℝ} (hP : 0 ≤ P)
    (hw : (clocks t).real {ω | ¬Central t e ω} ≤ P)
    (h : ∀ x : ℤ, |(x : ℝ)| ≤ t/2 →
      (clocks t).real {ω | ε*B t x + e/ε < |Q0 t 0 x ω - B t x|} ≤ P) :
    (clocks t).real {ω | ¬PanelCell t j ε e ω} ≤ 5*P := by
  let S := corners (cellSize t) j
  let E := {ω | ¬SmallOn (fun x y => Q0 t x y ω) (cell (cellSize t) j) e}
  let F (a : ℤ) := {ω | |(a : ℝ)| ≤ t/2 ∧
    (ε*B t a + e/ε < |Q0 t 0 a ω - B t a| ∨ ε*B t a + e/ε < |Q0 t a 0 ω - B t a|)}
  have hF (a : ℤ) : (clocks t).real (F a) ≤ P + P := by
    by_cases ha : |(a : ℝ)| ≤ t/2
    · have hr := second_endpoint a t (ε*B t a + e/ε)
      have hs := h (-a) (by simpa using ha)
      rw [B_even t a] at hr hs
      apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add (h a ha) (hr.trans hs)))
      exact measureReal_mono (fun _ hw => hw.2) (measure_ne_top _ _)
    · simp only [F,ha,false_and,Set.ofPred_false,measureReal_empty]
      exact add_nonneg hP hP
  have hU : (clocks t).real (⋃ a ∈ S, F a) ≤ 4*P := by
    apply (measureReal_biUnion_finset_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ S, (P+P) := Finset.sum_le_sum fun _ _ => hF _
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have hc : (S.card : ℝ) ≤ 2 := by
          exact_mod_cast (show S.card ≤ 2 from (Finset.card_insert_le _ _).trans (by simp))
        exact (mul_le_mul_of_nonneg_right hc (add_nonneg hP hP)).trans_eq (by ring)
  have hE : (clocks t).real E ≤ P := (central_shift _ _ _).trans hw
  apply le_trans _ (((measureReal_union_le _ _).trans (add_le_add hE hU)).trans_eq
    (show P+4*P = 5*P by ring))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  by_contra he
  apply hω
  refine ⟨by_contra fun hn => he (.inl hn),?_⟩
  intro a ha hz
  have hs : ω ∉ F a := fun he' => he (.inr
    (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,he'⟩⟩))
  exact ⟨le_of_not_gt fun hn => hs ⟨hz,.inl hn⟩,le_of_not_gt fun hn => hs ⟨hz,.inr hn⟩⟩

private theorem panel_parameters (hw : WindowTail) (hc : CenteredTail) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ j : ℤ,
        (clocks t).real {ω | ¬PanelCell t j ε (C * beta t * u^p) ω} ≤
          5*C * exp (-u) := by
  obtain ⟨C,p,δ,hC,hp,hδ,h₁⟩ := hw
  obtain ⟨D,r,d,hD,_,hd,h₂⟩ := hc.relative
  refine ⟨max C D,max p r,min δ d,lt_max_of_lt_left hC,lt_max_of_lt_left hp,
    lt_min hδ hd,?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop 1] with t h₁ h₂ ht u hu hu' ε hε hε' j
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hu₁ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_left _ _))
  have hu₂ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_right _ _))
  rw [mul_assoc (5 : ℝ)]
  apply panel_cell _ (by positivity)
  · apply le_trans _ ((h₁ _ hu hu₁).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le))
    apply measureReal_mono _ (measure_ne_top _ _)
    exact fun _ h g => h (g.mono (larger_error t hC (le_max_left _ _) (le_max_left _ _) hu))
  · intro y hy
    apply le_trans _ ((h₂ _ hu hu₂ y hy ε hε hε').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le))
    apply measureReal_mono _ (measure_ne_top _ _)
    exact fun _ he => lt_of_le_of_lt (add_le_add le_rfl (div_le_div_of_nonneg_right
      (larger_error t hD (le_max_right _ _) (le_max_right _ _) hu) hε.le)) he

def panelFactor (C : ℝ) := 5*C * ∑' j, cellWeightTail j

theorem panelFactor_nonneg (hC : 0 < C) : 0 ≤ panelFactor C :=
  mul_nonneg (by positivity) (tsum_nonneg cellWeightTail_nonneg)

theorem panel_cells (hw : WindowTail) (hc : CenteredTail) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (clocks t).real {ω | ¬PanelCells t ε C p u ω} ≤ panelFactor C * exp (-u) := by
  obtain ⟨C,p,d,hC,hp,hd,h⟩ := panel_parameters hw hc
  refine ⟨C,p,min (d/2) (1/2),hC,hp,by positivity,?_⟩
  filter_upwards [h,cellParameter_limit zero_lt_one (by norm_num : (0 : ℝ) < 2) hd]
    with t ht hl u hu hu' ε hε hε'
  let F (j : ℤ) := {ω | ¬PanelCell t j ε (C * beta t * (cellParameter u j)^p) ω}
  have hs : {ω | ¬PanelCells t ε C p u ω} ⊆ ⋃ j ∈ startCells t 2, F j := by
    intro ω hω
    by_contra he
    apply hω
    exact fun j hj => by_contra fun h' => he
      (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h'⟩⟩)
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ j ∈ startCells t 2, 5*C * exp (-u) * cellWeightTail j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_assoc _ (exp (-u)),← cellParameter_exp]
      exact ht _ (hu.trans (cellParameter_ge _ _)) ((hl u hu').2 j hj) ε hε hε' j
    _ = 5*C * exp (-u) * ∑ j ∈ startCells t 2, cellWeightTail j := by rw [Finset.mul_sum]
    _ ≤ _ := by
      unfold panelFactor
      rw [mul_right_comm (5*C) (∑' j, cellWeightTail j)]
      exact mul_le_mul_of_nonneg_left (cellWeightTail_summable.sum_le_tsum _
        (fun _ _ => cellWeightTail_nonneg _)) (by positivity)

end
end KPZ.Fields
