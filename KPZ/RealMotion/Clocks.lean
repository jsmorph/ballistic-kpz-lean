module

public import KPZ.BoxBounds.Clocks
public import KPZ.Response.MarkDepth
public import KPZ.Comparison.Motion.Slab

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

open Response.Marks (Tame)
open BoxBounds (clocksAt timeline read)

variable {w : ℝ → Slice} {L : ℕ} {s : ℝ}

structure Sound (w : ℝ → Slice) : Prop extends ClockPath.Regular w where
  depth : ∀ d, ∃ L, Tame L (w d)

theorem sound : ∀ᵐ ρ ∂process, Sound (clocksAt ρ) := by
  have hv (m : ℕ) : ∀ᵐ ρ ∂process, ∃ L, Tame L (clocksAt ρ m) := by
    filter_upwards [ClockPath.exact_history m,(clock_law 0 m).quasiMeasurePreserving.ae
      (Response.Marks.tame _)] with ρ hr ht
    rw [clocksAt,hr]
    exact ⟨_,ht⟩
  filter_upwards [ClockPath.regular_history,ae_all_iff.mpr hv] with ρ hr ht
  refine ⟨hr,fun d => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt d
  obtain ⟨L,hL⟩ := ht m
  exact ⟨L,hr.consistent d,fun i B =>
    (depth_mono (hr.prefix hm.le B).sublist i).trans (hL.bound i B)⟩

theorem tame_read (hw : ClockPath.Regular w) (hv : Tame L (w v))
    (ha : a ≤ d) (hd : d ≤ v) : Tame L (read w a d) :=
  ⟨BoxBounds.consistent hw ha,fun i B =>
    (depth_mono ((List.drop_sublist _ _).trans (hw.prefix hd B).sublist) i).trans (hv.bound i B)⟩

theorem Sound.read_finite (hw : Sound w) (a d : ℝ) (i : ℤ) : FiniteDepth (read w a d) i := by
  obtain ⟨L,hL⟩ := hw.depth d
  exact ⟨_,fun B => (depth_mono (List.drop_sublist _ _) i).trans (hL.bound i B)⟩

theorem Sound.pasting (hw : Sound w) (ha : a ≤ d) (hd : d ≤ e) :
    Pasting false (read w a d) (read w d e) (read w a e) := by
  have h₁ := BoxBounds.consistent hw.toRegular ha
  have h₂ := BoxBounds.consistent hw.toRegular hd
  have h₃ := hw.read_finite a e
  have he : read w a e = KPZ.join (read w a d,read w d e) :=
    funext (BoxBounds.read_append hw.toRegular ha hd)
  rw [he] at h₃ ⊢
  exact ⟨fun f g => passage_join h₁ h₂ (h₃ _) f g,
    fun f => passage_split (hw.read_finite a d) (hw.read_finite d e) h₁ h₂ (h₃ _) f⟩

theorem Sound.coherent (hw : Sound w) (s : ℝ) : Coherent Set.univ (timeline w s) := by
  refine ⟨?_,fun _ _ _ ha hd => hw.pasting (add_le_add_right ha s) (add_le_add_right hd s)⟩
  intro a d _ _ i
  obtain ⟨k,hk,_⟩ := score_above ((Reversal.score_threshold
    (hw.read_finite (s+a) (s+d) i)).mpr ⟨∅,Leg.wait _ i⟩)
  simp [timeline,reaches,scoreAt,hk]

def paths (n : ℝ≥0) (ρ : Timeline) := clocksAt (timeShift (-(n:ℝ)) ρ)

/-- Histories on (a,d] read from the right-continuous clock path
with origin at the left end of the slab [−n,n]. -/
def slab (n : ℝ≥0) (ρ : Timeline) := timeline (paths n ρ) n

theorem sound_paths (n : ℝ≥0) : ∀ᵐ ρ ∂process, Sound (paths n ρ) :=
  (timeShift_law (-(n:ℝ))).quasiMeasurePreserving.ae sound

theorem slab_exact (ha : -(n:ℝ) ≤ a) (had : a ≤ d) :
    ∀ᵐ ρ ∂process, slab n ρ (a,d) = ρ (a,d) := by
  filter_upwards [(timeShift_law (-(n:ℝ))).quasiMeasurePreserving.ae
    (BoxBounds.read_ae (show 0 ≤ (n:ℝ)+a by linarith)
      (show (n:ℝ)+a ≤ n+d by linarith))] with ρ hρ
  simpa [slab,paths,timeline,timeShift,add_comm (n:ℝ)] using hρ

theorem slab_law (ha : -(n:ℝ) ≤ a) (had : a ≤ d) :
    MeasurePreserving (fun ρ => slab n ρ (a,d)) process (clocks (duration a d)) :=
  (clock_law a d).congr ((BoxBounds.read_measurable _ _).comp
    (timeShift_law _).measurable) ((slab_exact ha had).mono fun _ h => h.symm)

end
end KPZ.RealMotion
