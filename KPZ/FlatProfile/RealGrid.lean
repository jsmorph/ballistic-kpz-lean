module

public import KPZ.FlatProfile.Sandwich

@[expose] public section

namespace KPZ.FlatProfile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Profiles Calibration Fields Interpolation Intrinsic Intervals Geodesics KPZDirectedLandscape
noncomputable section

variable {n m : ℕ} {w α R δ : ℝ} {η : Timeline} {P : FieldLaw}
  {W A : ℕ → ℝ} {k : ℕ → ℕ}


variable {s t : ℝ≥0}

def realLayer (t : ℝ≥0) (w α : ℝ) (η : Timeline) : Passage :=
  Laws.reverseField ⟨fun z => rectangle (Interpolation.scale w t z.1) (Intrinsic.value α) η,
    (continuous_rectangle w t (fun i => Intrinsic.value α i η)).comp continuous_subtype_val⟩

@[fun_prop] theorem measurable_realLayer (t : ℝ≥0) (w α : ℝ) : Measurable (realLayer t w α) := by
  apply Spatial.continuous_reverseField.measurable.comp
  exact ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_rectangle _
    (measurable_value α)

@[simp] theorem realLayer_nat (n : ℕ) (w α : ℝ) : realLayer n w α = Spatial.layer n w α := by
  ext η z
  simp [realLayer,Spatial.layer,Intrinsic.field,Laws.reverseField]
  rfl

def realGrid (t : ℝ≥0) (w α : ℝ) (k : ℤ → ℝ) : Line :=
  ⟨fun y => line (w*y) (fun i => (k i - speed*t)/α),
    continuous_line (f := fun i _ => (k i - speed*t)/α)
      (by fun_prop) (fun _ => continuous_const)⟩

@[fun_prop] theorem measurable_realGrid (t : ℝ≥0) (w α : ℝ) :
    Measurable (realGrid t w α) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun _ => ?_
  exact measurable_line _ (fun i => ((measurable_pi_apply i).sub_const (speed*t)).div_const _)

@[simp] theorem realGrid_nat (n : ℕ) (w α : ℝ) : realGrid n w α = PointSource.gridLine n w α := by
  ext k x
  simp [realGrid,PointSource.gridLine]

def realProfile (t : ℝ≥0) (w α : ℝ) (ω : Slice) : Line :=
  realGrid t w α (fun i => height i ω)

def realPoint (t : ℝ≥0) (w α : ℝ) (ω : Slice) : Line :=
  realGrid t w α (fun i => ↑((PointSource.kernel 0 i ω).unbotD 0))

@[fun_prop] theorem measurable_realProfile (t : ℝ≥0) (w α : ℝ) :
    Measurable (realProfile t w α) :=
  (measurable_realGrid _ _ _).comp (by fun_prop : Measurable (fun ω i => (height i ω : ℝ)))

theorem aemeasurable_realPoint (s t : ℝ≥0) (w α : ℝ) :
    AEMeasurable (realPoint t w α) (clocks s) := by
  refine ((measurable_realGrid t w α).comp
    ((Measurable.of_eval (f := fun ω i => score0 i 0 ω) (fun _ => measurable_score0 _ _)).comp
      (reverse_clocks s).measurable)).aemeasurable.congr ?_
  filter_upwards [PointSource.kernel_ae s] with ω h
  simp only [realPoint,Function.comp_apply,h,score0]

def realClocks (s : ℝ≥0) (η : Timeline) := reverse (Spatial.history s η)

theorem realClocks_law (s : ℝ≥0) : MeasurePreserving (realClocks s) process (clocks s) :=
  (reverse_clocks s).comp (past_clock s)

theorem reverse_realClocks (s : ℝ≥0) (η : Timeline) :
    reverse (realClocks s η) = Spatial.history s η := by
  funext B
  exact List.reverse_reverse _

def boundary (t : ℝ≥0) (w α : ℝ) (s : ℝ≥0) (η : Timeline) : Triple :=
  (realLayer t w α η,realProfile t w α (realClocks s η),
    PointSource.parabolic (realPoint t w α (realClocks s η)))

def realJoint (t : ℝ≥0) (w α : ℝ) := boundary t w α t

def realInterpolated (t : ℝ≥0) (w α : ℝ) (η : Timeline) : Triple :=
  extend (realLayer t w α η,realProfile t w α (realClocks t η))

theorem aemeasurable_boundary (t : ℝ≥0) (w α : ℝ) (s : ℝ≥0) :
    AEMeasurable (boundary t w α s) process :=
  (measurable_realLayer _ _ _).aemeasurable.prodMk
    (((measurable_realProfile _ _ _).comp (realClocks_law _).measurable).aemeasurable.prodMk
      (PointSource.continuous_parabolic.measurable.comp_aemeasurable
        ((aemeasurable_realPoint s _ _ _).comp_quasiMeasurePreserving
          (realClocks_law s).quasiMeasurePreserving)))

@[simp] theorem realJoint_nat (n : ℕ) (w α : ℝ) : realJoint n w α = joint n w α := by
  funext η
  simp only [realJoint,boundary,realLayer_nat,realProfile,realPoint,realGrid_nat]
  rfl

private theorem realGrid_mono {k l : ℤ → ℝ} (h : ∀ i, k i ≤ l i) (hα : 0 ≤ α)
    (t : ℝ≥0) (w x : ℝ) : realGrid t w α k x ≤ realGrid t w α l x := by
  have hf (i) := div_le_div_of_nonneg_right (sub_le_sub_right (h i) (speed*t)) hα
  simp only [realGrid,ContinuousMap.coe_mk,line,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hf _) (sub_nonneg.mpr (Int.fract_lt_one _).le))
    (mul_le_mul_of_nonneg_left (hf _) (Int.fract_nonneg _))

private theorem kernel_mono {ω ψ : Slice} (h : ∀ B, (ω B).Sublist (ψ B)) {i : ℤ}
    (hω : FiniteDepth ω i) (hψ : FiniteDepth ψ i) :
    score0 i 0 ω ≤ score0 i 0 ψ := by
  cases he : passageScore i 0 ω using WithBot.recBotCoe with
  | bot => simp [score0,he]
  | coe n =>
    obtain ⟨B,hB⟩ := (Reversal.score_threshold hω).mp he.ge
    have hl := (Reversal.score_threshold hψ).mpr ⟨B,hB.mono (h B)⟩
    cases hf : passageScore i 0 ψ using WithBot.recBotCoe with
    | bot => simp [hf] at hl
    | coe m =>
      have hnm : n ≤ m := WithBot.coe_le_coe.mp (hl.trans hf.le)
      simpa [score0,he,hf] using hnm

private theorem ordered (hs : s ≤ t) (r : ℝ≥0) (w : ℝ) (hα : 0 ≤ α) :
    ∀ᵐ η ∂process, ∀ x, (boundary r w α s η).2.1 x ≤ (boundary r w α t η).2.1 x ∧
      (boundary r w α s η).2.2 x ≤ (boundary r w α t η).2.2 x := by
  filter_upwards [Intervals.concat (neg_le_neg (NNReal.coe_le_coe.mpr hs))
      (neg_nonpos.mpr s.coe_nonneg),
    (past_clock s).quasiMeasurePreserving.ae (finite_depth s),
    (past_clock t).quasiMeasurePreserving.ae (finite_depth t)] with η he hd hd' x
  have h (B : Box) : (Spatial.history s η B).Sublist (Spatial.history t η B) := by
    rw [Spatial.history,Spatial.history,he]
    exact List.sublist_append_right _ _
  constructor
  · apply realGrid_mono _ hα
    intro i
    rw [height_reversal,Function.comp_apply,Function.comp_apply,reverse_realClocks,reverse_realClocks]
    exact Nat.cast_le.mpr (ciSup_le fun B => (best_mono (h B) i).trans ((hd' i).le_seed B))
  apply add_le_add_left
  apply realGrid_mono _ hα
  intro i
  rw [PointSource.kernel_eq _ _ (by rw [reverse_realClocks]; exact hd i),
    PointSource.kernel_eq _ _ (by rw [reverse_realClocks]; exact hd' i),
    reverse_realClocks,reverse_realClocks]
  exact kernel_mono h (hd i) (hd' i)

theorem between_boundary {r : ℝ≥0} (hr : r ≤ s) (hs : s ≤ t) (w : ℝ) (hα : 0 ≤ α) :
    ∀ᵐ η ∂process, Between (boundary s w α r η) (realJoint s w α η)
      (boundary s w α t η) := by
  filter_upwards [ordered hr s w hα,ordered hs s w hα] with η h h'
  exact ⟨rfl,rfl,fun x => ⟨⟨(h x).1,(h' x).1⟩,(h x).2,(h' x).2⟩⟩

end

end KPZ.FlatProfile
