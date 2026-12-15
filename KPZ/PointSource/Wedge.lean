module

public import KPZ.PointSource
public import KPZ.Profiles.Rescale

@[expose] public section

namespace KPZ.PointSource

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Profiles Interpolation Intrinsic Geodesics KPZDirectedLandscape
open Intervals

def initial (i j : ℤ) : WithBot ℕ := if j = i then 0 else ⊥

def kernel (i j : ℤ) (ω : Slice) : WithBot ℕ :=
  ⨆ B, evolve 1 (initial i) (ω B) j

theorem in_box (i j : ℤ) (r : History) (k : ℕ) :
    (k : WithBot ℕ) ≤ evolve 1 (initial i) r j ↔ Leg r.reverse j i k := by
  constructor
  · intro h
    obtain ⟨w,p,he⟩ := height_attained 1 (initial i) r.reverse j
    rw [List.reverse_reverse] at he
    rw [he,initial,nsmul_one] at h
    split at h
    next h₁ =>
      rw [zero_add] at h
      exact ⟨w,p,h₁,WithBot.coe_le_coe.mp h⟩
    next => simp at h
  · rintro ⟨w,p,he,hk⟩
    have hl := p.le_height 1 (initial i)
    rw [List.reverse_reverse,he,initial,ite_eq_left rfl,zero_add,nsmul_one] at hl
    exact (WithBot.coe_le_coe.mpr hk).trans hl

theorem kernel_eq {ω : Slice} (i j : ℤ) (hd : FiniteDepth (reverse ω) j) :
    kernel i j ω = passageScore j i (reverse ω) := by
  have he (k : ℕ) : (k : WithBot ℕ) ≤ passageScore j i (reverse ω) ↔
      ∃ B, (k : WithBot ℕ) ≤ evolve 1 (initial i) (ω B) j := by
    simp only [Reversal.score_threshold hd,reverse,in_box]
  have hu (B : Box) : evolve 1 (initial i) (ω B) j ≤ passageScore j i (reverse ω) := by
    cases e : evolve 1 (initial i) (ω B) j using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe n => exact (he n).mpr ⟨B,e.ge⟩
  apply IsGreatest.csSup_eq
  refine ⟨?_,by rintro _ ⟨B,rfl⟩; exact hu B⟩
  cases e : passageScore j i (reverse ω) using WithBot.recBotCoe with
  | bot => exact ⟨∅,le_bot_iff.mp ((hu ∅).trans e.le)⟩
  | coe n =>
    obtain ⟨B,hB⟩ := (he n).mp e.ge
    exact ⟨B,le_antisymm ((hu B).trans e.le) hB⟩

theorem kernel_ae (t : ℝ≥0) :
    ∀ᵐ ω ∂clocks t, ∀ i j, kernel i j ω = passageScore j i (reverse ω) := by
  filter_upwards [(reverse_clocks t).quasiMeasurePreserving.ae (finite_depth t)] with ω h i j
  exact kernel_eq i j (h j)

def gridLine (n : ℕ) (w α : ℝ) (k : ℤ → ℝ) : Line :=
  ⟨fun y => line (w*y) (fun i => (k i - speed*n)/α),
    continuous_line (f := fun i _ => (k i - speed*n)/α)
      (by fun_prop) (fun _ => continuous_const)⟩

def profile (n : ℕ) (w α : ℝ) (ω : Slice) : Line :=
  gridLine n w α (fun i => ↑((kernel 0 i ω).unbotD 0))

theorem profile_grid {w : ℝ} (hw : 0 < w) (n : ℕ) (α : ℝ) (ω : Slice) (i : ℤ) :
    profile n w α ω (i/w) = ((↑((kernel 0 i ω).unbotD 0) : ℝ) - speed*n)/α := by
  simp only [profile,gridLine,ContinuousMap.coe_mk,mul_div_cancel₀ _ hw.ne',line_int]

def scores (n : ℕ) (w α : ℝ) (ω : Slice) :=
  gridLine n w α (fun i => score0 i 0 ω)

@[fun_prop] theorem measurable_scores (n : ℕ) (w α : ℝ) : Measurable (scores n w α) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun y => ?_
  exact measurable_line _ (fun i => ((measurable_score0 i 0).sub_const (speed*n)).div_const _)

theorem profile_ae (n : ℕ) (w α : ℝ) :
    profile n w α =ᵐ[clocks n] scores n w α ∘ reverse := by
  filter_upwards [kernel_ae n] with ω h
  simp only [profile,Function.comp_apply,scores,h,score0]

theorem steps_unit (n : ℕ) : steps n unitTime = n := by
  simp [steps,stretch_val,unitTime]

theorem step_unit {n : ℕ} (hn : 0 < n) : stepTime n unitTime = unitTime := by
  have hk : 0 < steps n unitTime := by rwa [steps_unit]
  ext
  rw [stepTime_val hn hk,steps_unit,div_self (Nat.cast_pos.mpr hn).ne']
  rfl

theorem layer_profile {n : ℕ} (hn : 0 < n) (w α : ℝ) (η : Timeline) :
    Flat.fromPoint unitTime 0 0 (Spatial.layer n w α η) =
      scores n w α (Spatial.history n η) := by
  have hk : 0 < steps n unitTime := by rwa [steps_unit]
  have he := Spatial.layer_eval hn hk w α 0
  rw [step_unit hn,steps_unit] at he
  ext y
  simp only [Flat.fromPoint_apply,zero_add,he]
  simp only [scores,gridLine,ContinuousMap.coe_mk,mul_zero,Free.line_zero,Q0,NNReal.coe_natCast]
  apply congrArg (line (w*y))
  funext i
  ring


theorem aemeasurable_profile (n : ℕ) (w α : ℝ) :
    AEMeasurable (profile n w α) (clocks n) :=
  ((measurable_scores n w α).comp (reverse_clocks n).measurable).aemeasurable.congr
    (profile_ae n w α).symm

def profileLaw (n : ℕ) (w α : ℝ) : LineLaw :=
  ⟨(clocks n).map (profile n w α),
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_profile n w α)).mpr inferInstance⟩

theorem profile_law {n : ℕ} (hn : 0 < n) (w α : ℝ) :
    profileLaw n w α = (Spatial.layerLaw n w α).map (Flat.fromPoint unitTime 0 0) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (clocks n).map (profile n w α) = (Spatial.layerLaw n w α : Measure Passage).map _
  have ht := Spatial.layer_law n w α
  have hc : MeasurePreserving (Spatial.history n) process (clocks n) := past_clock n
  have he : Flat.fromPoint unitTime 0 0 ∘ Spatial.layer n w α =
      scores n w α ∘ Spatial.history n := funext (layer_profile hn w α)
  rw [Measure.map_congr (profile_ae n w α),← Measure.map_map (measurable_scores n w α)
    (reverse_clocks n).measurable,(reverse_clocks n).map_eq,← ht.map_eq,
    Measure.map_map (Flat.continuous_fromPoint _ _ _).measurable ht.measurable,he,
    ← Measure.map_map (measurable_scores _ _ _) hc.measurable,hc.map_eq]

end
end KPZ.PointSource
