module

public import KPZ.Response.FlatOscillation
public import KPZ.Response.Coding

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium Calibration

def coupledSlopes (p : Profile × Slice) := realSlopes (advance p.1 p.2)

def coupledFlat (p : Profile × Slice) := reverse p.2

def coupledError (i : ℤ) (p : Profile × Slice) :=
  walk i (coupledSlopes p) - flatIncrement i (coupledFlat p)

def coupling (ρ : ProbabilityMeasure Profile) (N : ℝ≥0) :=
  (ρ : Measure Profile).prod (clocks N)

instance (ρ : ProbabilityMeasure Profile) (N : ℝ≥0) : IsProbabilityMeasure (coupling ρ N) := by
  unfold coupling
  infer_instance

@[fun_prop] theorem measurable_coupledSlopes : Measurable coupledSlopes :=
  measurable_realSlopes.comp measurable_advance

@[fun_prop] theorem measurable_coupledFlat : Measurable coupledFlat :=
  (reverse_clocks 0).measurable.comp measurable_snd

@[fun_prop] theorem measurable_coupledError (i : ℤ) : Measurable (coupledError i) :=
  ((measurable_walk i).comp measurable_coupledSlopes).sub
    ((measurable_flatIncrement i).comp measurable_coupledFlat)

variable {ρ : ProbabilityMeasure Profile}

theorem coupledSlopes_law (hρ : StationarySlopes ρ) (N : ℝ≥0) :
    MeasurePreserving coupledSlopes (coupling ρ N) (stationaryLaw ρ) :=
  (realSlopes_law ρ).comp (hρ.stationary N)

theorem coupledFlat_law (ρ : ProbabilityMeasure Profile) (N : ℝ≥0) :
    MeasurePreserving coupledFlat (coupling ρ N) (clocks N) :=
  (reverse_clocks N).comp measurePreserving_snd

theorem evolved_zero {ω : Slice} (hω : Regular ω) (i : ℤ) :
    evolved 0 ω i = flatLevel i (reverse ω) := by
  have he : initial 0 = 0 := by ext j; simp [initial,walk]
  rw [evolved,he,flatLevel]
  apply le_antisymm
  · obtain ⟨B,w,hp,h⟩ := evolution_attained 0 hω i
    simpa [h] using (Nat.cast_le.mpr (hp.le_best.trans ((hω.2 i).le_seed B)) :
      (score w : ℝ) ≤ seed i (reverse ω))
  · obtain ⟨B,w,hp,h⟩ := (hω.2 i).attained
    simpa [h] using path_le_evolution 0 hω hp

private theorem walk_gradient (f : Heights) (i : ℤ) :
    walk i (fun j => f j - f (j-1)) = f i - f 0 := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [walk_step,ih,add_sub_cancel_right]
    ring
  | pred n ih =>
    have h := walk_step (fun j => f j - f (j-1)) (-n-1)
    rw [sub_add_cancel,ih] at h
    linarith

private theorem walk_sum {R : ℕ} {i : ℤ} (hi : i ∈ window 0 R) (f : Heights) :
    |walk i f| ≤ ∑ j ∈ window 0 R, |f j| := by
  rw [mem_window,sub_zero] at hi
  rcases le_total 0 i with h|h
  · have he := walk_sub h f
    rw [walk_zero,sub_zero] at he
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro j hj
    rw [mem_window]
    rw [Finset.mem_Ioc] at hj
    omega
  · have he := walk_sub h f
    rw [walk_zero,zero_sub] at he
    rw [← abs_neg,he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro j hj
    rw [mem_window]
    rw [Finset.mem_Ioc] at hj
    omega

private theorem coupled_error_gradient {ω : Slice} (hω : Regular ω) (y : Profile) (i : ℤ) :
    coupledError i (y,ω) =
      walk i (fun j => gradientGap (j-1) (realSlopes y,ω)) := by
  let f := fun j => evolved (realSlopes y) ω j - evolved 0 ω j
  have he : (fun j => gradientGap (j-1) (realSlopes y,ω)) = fun j => f j - f (j-1) := by
    funext j
    simp only [f,gradientGap,sub_add_cancel]
    ring
  have hw : initial (realSlopes y) = fun j => pinned j y := funext (walk_realSlopes y)
  rw [he,walk_gradient,coupledError,coupledSlopes,walk_realSlopes,← stationary_anchor hω 0]
  simp only [f,flatIncrement,coupledFlat,anchor,output,evolved_zero hω]
  simp only [evolved,hw]
  ring

theorem IntrinsicCoding.window_bound (h : IntrinsicCoding (stationaryLaw ρ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ R : ℕ,
      NormBound (coupling ρ N) (windowSup coupledError R) 1
        ((window 0 R).card * (C*beta N/spatialWidth N)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with N h R
  have hp := (realSlopes_law ρ).prod (MeasurePreserving.id (clocks N))
  apply (NormBound.finset_sum le_rfl (fun j : ℤ => ((h (j-1)).comp hp).abs)
    (window 0 R)).mono_ae (measurable_windowSup measurable_coupledError R).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae N)] with p hp
  rw [abs_of_nonneg (windowSup_nonneg _ _ _)]
  apply le_trans _ (le_abs_self _)
  apply windowSup_le
  intro i hi
  rw [coupled_error_gradient hp]
  exact walk_sum hi _

end Response

end
end KPZ
