module

public import KPZ.Fields.Relative

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {α q C p E u : ℝ} {t : ℝ≥0} {ω : Slice}

theorem cell_relative_measurable (α : ℝ) (t : ℝ≥0) (q b : ℝ) (j : ℤ) :
    MeasurableSet {ω | CellRelative α t q b j ω} := by
  simp only [CellRelative,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => accuratePair_measurable _ _ _ _

private theorem cell_relative_shift (α : ℝ) (t : ℝ≥0) (q b : ℝ) (j : ℤ) :
    (clocks t).real {ω | ¬CellRelative α t q b j ω} ≤
      (clocks t).real {ω | ¬CellRelative α t q b 0 ω} := by
  let a := j*(cellSize t : ℤ)
  apply le_trans _ ((relabel_clocks (Equiv.addRight a) t).measureReal_preimage
    (cell_relative_measurable _ _ _ _ _).compl.nullMeasurableSet).le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hn h
  apply hn
  intro x hx y hy
  have hx' : x-a ∈ cell (cellSize t) 0 := by
    simp only [cell,Finset.mem_Ico,zero_mul,zero_add] at hx ⊢
    unfold a
    omega
  have he : ((y-a : ℤ) : ℝ) - ((x-a : ℤ) : ℝ) = y - (x : ℝ) := by push_cast; ring
  simpa only [AccuratePair,passageScore_shift,sub_add_cancel,shapeCost,he] using
    h (x-a) hx' (y-a) (by rwa [he])

def CostControl (t : ℝ≥0) (α E : ℝ) (ω : Slice) : Prop :=
  ∀ x y : ℤ, |(x : ℝ)| ≤ t → |(y : ℝ)-x| ≤ t/2 →
    AccuratePair t x y (α * shapeCost t x y + α * shapeCost t 0 x + E) ω

theorem cost_control_measurable (t : ℝ≥0) (α E : ℝ) :
    MeasurableSet {ω | CostControl t α E ω} := by
  simp only [CostControl,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => accuratePair_measurable _ _ _ _

theorem CostControl.mono (h : CostControl t α E ω) {D : ℝ} (he : E ≤ D) :
    CostControl t α D ω :=
  fun x y hx hy => (h x y hx hy).mono (add_le_add le_rfl he)

theorem CostControl.origin (h : CostControl t α E ω) {y : ℤ} (hy : |(y : ℝ)| ≤ t/2) :
    AccuratePair t 0 y (α * shapeCost t 0 y + E) ω := by
  have hh := h 0 y (by simp) (by simpa using hy)
  simpa [shapeCost,loss_zero] using hh

private theorem shifted_bound {δ : ℝ} (hC : 0 < C)
    (h : ∀ v : ℝ, 1 ≤ v → v ≤ (t : ℝ)^δ →
      (clocks t).real {ω | ¬CellRelative α t q (C * beta t * v^p) 0 ω} ≤ C * exp (-v))
    (hu : 1 ≤ u) (hl : ∀ j ∈ startCells t 1, cellParameter u j ≤ (t : ℝ)^δ) :
    (clocks t).real {ω | ¬∀ j ∈ startCells t 1,
      CellRelative α t q (C * beta t * (cellParameter u j)^p) j ω} ≤
          (C * ∑' j, cellWeightTail j) * exp (-u) := by
  let F (j : ℤ) := {ω | ¬CellRelative α t q (C * beta t * (cellParameter u j)^p) j ω}
  apply le_trans _ (le_trans (measureReal_biUnion_finset_le (μ := clocks t) (startCells t 1) F) ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    by_contra he
    apply hω
    exact fun j hj => by_contra fun h' => he
      (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h'⟩⟩)
  calc
    _ ≤ ∑ j ∈ startCells t 1, C * exp (-u) * cellWeightTail j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_assoc,← cellParameter_exp]
      exact (cell_relative_shift _ _ _ _ _).trans (h _ (hu.trans (cellParameter_ge _ _)) (hl j hj))
    _ = C * exp (-u) * ∑ j ∈ startCells t 1, cellWeightTail j := by rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_right_comm C (∑' j, cellWeightTail j)]
      exact mul_le_mul_of_nonneg_left (cellWeightTail_summable.sum_le_tsum _
        (fun _ _ => cellWeightTail_nonneg _)) (by positivity)

theorem RelativeLocal.control (h : RelativeLocal α (1/2)) (hα : 0 < α) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
        (clocks t).real {ω | ¬CostControl t α (C * beta t * u^p) ω} ≤ C * exp (-u) := by
  obtain ⟨C,p,d,hC,hp,hd,h⟩ := h
  obtain ⟨D,hD,he⟩ := tile_absorb hC hp hα
  let M := max D (C * ∑' j, cellWeightTail j)
  refine ⟨M,p,min (d/2) (1/2),lt_max_of_lt_left hD,hp,by positivity,?_⟩
  filter_upwards [h,cellParameter_limit zero_lt_one zero_lt_one hd,eventually_gt_atTop 0]
    with t ht hl ht' u hu hu'
  apply le_trans _ ((shifted_bound hC ht hu (hl u hu').2).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hn hh
  apply hn
  intro x y hx hy
  obtain ⟨j,hj⟩ : ∃ j, x ∈ cell (cellSize t) j := ⟨_,mem_cell (cellSize_pos ht') _⟩
  have hp' := NNReal.coe_pos.mpr ht'
  have h₁ := he ht' hu (zero_mem_cell (cellSize_pos ht')) hj
    (by rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos hp',div_le_one hp']; exact hx)
  have h₂ := hh j (startCells_mem ht' hj (by simpa using hx)) x hj y
    (by rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']; linarith)
  apply h₂.mono
  have h₃ := larger_error t hD (show D ≤ M from le_max_left _ _) (le_refl p) hu
  linarith only [h₁,h₃]

def Slab (t : ℝ≥0) (c α E : ℝ) (ω : Slice) : Prop :=
  Restricted t ω ∧ FarLower t c ω ∧ CostControl t α E ω

theorem slab_measurable (t : ℝ≥0) (c α E : ℝ) : MeasurableSet {ω | Slab t c α E ω} :=
  (restricted_measurable t).inter ((far_lower_measurable t c).inter
    (cost_control_measurable t α E))

def SlabBounds (c : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1/2 →
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
        (clocks t).real {ω | ¬Slab t c α (C * beta t * u^p) ω} ≤ C * exp (-u)

theorem slab_bounds (ha : AngularContraction) (hc : CenteredTail) (hg : BetaGrowth) :
    ∃ c : ℝ, 0 < c ∧ SlabBounds c := by
  obtain ⟨c,hc₀,_,hf⟩ := far_lower_of_loss (ha.loss_pos (by norm_num) (by norm_num))
  refine ⟨c,hc₀,?_⟩
  intro α hα hα'
  obtain ⟨C,p,d,hC,hp,hd,h⟩ := (relative_of_growth ha hc hg hα (by linarith)
    (by norm_num : (1/2 : ℝ) < 1)).control hα
  let D := 1 + (6*(2*maxSpeed+1)+1 + C)
  have hm := maxSpeed_pos
  have hD : C ≤ D := by unfold D; linarith
  refine ⟨D,p,min d (1/8),hC.trans_le hD,hp,by positivity,?_⟩
  filter_upwards [h,hf,eventually_ge_atTop 1] with t h hf ht u hu hu'
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hu₁ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_left _ _))
  have hu₂ := hu'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_right _ _))
  have hu₃ : u ≤ t := hu₂.trans (by
    simpa using rpow_le_rpow_of_exponent_le ht' (by norm_num : (1/8 : ℝ) ≤ 1))
  have hr := (restricted_estimate t).trans (exp_monotone (neg_le_neg hu₃))
  apply le_trans _ ((measureReal_union_le _ _).trans
    ((add_le_add hr ((measureReal_union_le _ _).trans (add_le_add (hf u hu hu₂)
      (h u hu hu₁)))).trans ?_))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hn
    by_contra he
    apply hn
    have hh : CostControl t α (C * beta t * u^p) ω :=
      by_contra fun h' => he (.inr (.inr h'))
    exact ⟨by_contra fun h' => he (.inl h'),by_contra fun h' => he (.inr (.inl h')),
      hh.mono (larger_error t hC hD le_rfl hu)⟩
  · unfold D
    exact le_of_eq (by ring)

end
end KPZ.Fields
