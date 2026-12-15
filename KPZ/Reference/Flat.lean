module

public import KPZ.Reference.Convergence

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}
  {γ : ProbabilityMeasure Realization} {κ : ℕ → ℕ}

def flat (m : ℕ) (z : Environment) := ascend (2*m) 0 z m

def scaledFlat (h : ℝ) (n : ℕ) (z : Environment) := flat (half h n) z / (2*n)

@[fun_prop] theorem measurable_flat (m : ℕ) : Measurable (flat m) :=
  (measurable_pi_apply _).comp (measurable_ascend _ measurable_const measurable_id)

@[fun_prop] theorem measurable_scaledFlat (h : ℝ) (n : ℕ) : Measurable (scaledFlat h n) :=
  (measurable_flat _).div_const _

theorem valueAt_zero (h : ℝ) :
    ∀ᶠ n in atTop, ∀ (x : Row) (z : ℕ → Environment),
      valueAt 0 h 0 x 0 z n = scaledFlat h n (z n) := by
  filter_upwards [input_exact 0,eventually_gt_atTop 0] with n hn hp x z
  have he : profile (input 0 n (x,0)) 0 = 0 := by
    funext i
    have hi := hn (x,0) i
    simpa [scaledInput,div_eq_zero_iff,hp.ne',profile] using hi
  simp only [valueAt,trial,scaledOutput,height,he,site_zero,add_zero,scaledFlat,flat]

theorem Coupled.flat_output (h : Coupled Q τ γ κ) (hb : Brownian.Law σ 2) (hs : Flat.Growth σ)
    (hQ : Laws.Limit Q) (hc : Coercivity Q) :
    TendstoInMeasure (draws σ γ) (fun n w => scaledFlat τ.val (κ n) (w.2.1 (κ n)))
      atTop (fun w => Flat.output τ 0 w.2.2) := by
  obtain ⟨η,hη,hc⟩ := hc
  refine ((h.total_bound hb 0 0).comp h.diverges).convergence (fun n =>
    (measurable_scaledFlat _ _).comp
      ((measurable_pi_apply (κ n)).comp (measurable_fst.comp measurable_snd)))
    (fun n => (measurable_gap τ (0+1) 0 (κ n)).add (measurable_gap τ (0-1) 0 (κ n)))
    ((Flat.measurable_output _ _).comp (measurable_snd.comp measurable_snd)) ?_
  have hx : ∀ᵐ w ∂draws σ γ, Regular w.1.1 :=
    (measurePreserving_fst.comp measurePreserving_fst).quasiMeasurePreserving.ae regular_ae
  have hf : ∀ᵐ w ∂draws σ γ, Sublinear w.1.2 :=
    (measurePreserving_snd.comp measurePreserving_fst).quasiMeasurePreserving.ae hs
  have hz : ∀ᵐ w ∂draws σ γ, KernelLimit τ w.2.1 w.2.2 κ :=
    Measure.quasiMeasurePreserving_snd.ae h.limit
  have hl : ∀ᵐ w ∂draws σ γ, Free.Coercive η (Laws.reverseField w.2.2) :=
    ((hQ.reversal.comp h.landscape).comp measurePreserving_snd).quasiMeasurePreserving.ae hc
  filter_upwards [hx,hf,hz,hl] with w hw hv hk hl M ε hε
  have hd : localized τ (addDrift (linearDrift 0) (0,w.2.2)) := by
    simp only [linearDrift_zero,addDrift,add_zero]
    exact Profiles.localize τ hl hη sublinear_zero
  have hu := eventually_close hw rfl sublinear_zero hv h.diverges hk hd 0 M hε
  filter_upwards [hu,h.diverges.eventually (valueAt_zero τ.val)] with n hn he
  simpa only [Rat.cast_zero,he,linearDrift_zero,addDrift,add_zero,Flat.output,Flat.terminal]
    using hn

theorem Approximation.flat (ha : Approximation Q) (hs : Flat.Growth σ)
    (hn : Normalized σ Q) (τ : Time) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
      TendstoInDistribution (fun n => scaledFlat τ.val (κ n)) atTop (Slabs.maximum τ)
      (fun _ => field) (Q : Measure Passage) := by
  obtain ⟨γ,κ,h⟩ := ha τ
  refine ⟨κ,h.diverges,?_⟩
  have hv : MeasurePreserving (fun w : Draw => w.2.2) (draws σ γ) (Q : Measure Passage) :=
    h.landscape.comp measurePreserving_snd
  have hu (n : ℕ) : MeasurePreserving (fun w : Draw => w.2.1 n) (draws σ γ) field :=
    (h.lattice n).comp measurePreserving_snd
  have ht := (h.flat_output hn.brownian hs hn.field hn.coercivity).tendstoInDistribution
    (fun n => ((measurable_scaledFlat _ (κ n)).comp (hu (κ n)).measurable).aemeasurable)
  have he := Flat.output_maximum hn τ
  refine ⟨fun n => (measurable_scaledFlat _ _).aemeasurable,he.aemeasurable_snd,?_⟩
  have hl := ht.tendsto
  have hEq : (draws σ γ).map (fun w => Flat.output τ 0 w.2.2) =
      (Q : Measure Passage).map (Slabs.maximum τ) :=
    ((Measure.map_map (Flat.measurable_output τ 0) hv.measurable).symm.trans
      (congrArg (Measure.map _) hv.map_eq)).trans he.map_eq
  simp only [hEq] at hl
  refine hl.congr fun n => Subtype.ext ?_
  exact (Measure.map_map (measurable_scaledFlat _ _) (hu (κ n)).measurable).symm.trans
    (congrArg (Measure.map _) (hu (κ n)).map_eq)

end
end KPZ.Reference
