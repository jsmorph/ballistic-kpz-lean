module

public import KPZ.Response.PanelCount
public import KPZ.Response.Itinerary

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration
open scoped ENNReal

namespace Usable

open Exposure

variable {n : ℕ} {t : ℝ≥0} {D : ℝ} {a : ℤ}

def Steps (x : Chain n) (k : Fin n → ℕ) (r : Sequence n) : Prop :=
  ∀ i, ∃ w : List Move, Path (r i) (x i.castSucc) w ∧ endpoint (x i.castSucc) w = x i.succ ∧
    score w = k i

def ManySteps (t : ℝ≥0) (D : ℝ) (a : ℤ) (r : Sequence n) : Prop :=
  ∀ x : Chain n, ∀ k : Fin n → ℕ, index t (x 0) = a → Steps x k r →
    (n:ℝ) * (speed*t - beta t) ≤ ∑ i, (k i:ℝ) →
    ∃ S : Finset (Fin n), n ≤ 2*S.card ∧ ∀ i ∈ S, Good t D (x i.castSucc) (x i.succ) (k i)

theorem many_steps (B : Box) (n : ℕ) (t : ℝ≥0) (D : ℝ) (a : ℤ) :
    (panelLaw B (fun _ : Fin n => t)).real {r | ¬ ManySteps t D a r} ≤
      (layers t n).real {ω | ¬Many t D a ω} := by
  have h : MeasurePreserving (fun ω : Layers n => fun i => ω i B) (layers t n)
      (panelLaw B (fun _ : Fin n => t)) :=
    measurePreserving_pi (fun _ : Fin n => clocks t) (fun _ => historyLaw B t)
      (f := fun _ (ω : Slice) => ω B) (fun _ => clocks_in _ _)
  rw [← h.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have hd := ae_all_iff.mpr fun i : Fin n =>
    (measurePreserving_eval (fun _ : Fin n => clocks t) i).quasiMeasurePreserving.ae (finite_depth t)
  filter_upwards [hd] with ω hω
  intro he hg
  apply he
  intro x k hx hs
  apply hg x k hx
  intro i
  obtain ⟨w,hw,hy,hk⟩ := hs i
  apply (fromSite_score (hω i (x i.castSucc))).mp
  refine ⟨B,w,hw,?_,hk.ge⟩
  rw [endpoint_disp] at hy
  omega

/-- The simultaneous estimate survives finite spatial restriction. -/
theorem finite_panels (hg : BetaGrowth) (hk : LocalKernel 0.99) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ (B J : Box) (n : ℕ),
      (panelLaw B (fun _ : Fin n => t)).real {r | ¬∀ a ∈ J, ManySteps t D (index t a) r} ≤
        J.card * exp (-(n:ℝ)) := by
  obtain ⟨D,hD,h⟩ := usable_panels hg hk
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with t ht B J n
  simp only [not_forall,Set.ofPred_exists]
  apply le_trans (measureReal_biUnion_finset_le _ _)
  apply le_trans (Finset.sum_le_sum (fun a _ =>
    (many_steps B n t D (index t a)).trans (ht _ _)))
  simp

end Usable

end Response

end
end KPZ
