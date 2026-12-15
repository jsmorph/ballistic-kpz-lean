module

public import KPZ.Response.ExposureIntegral
public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Harris
open scoped ENNReal

namespace Exposure

variable {ι : Type*} [DecidableEq ι]

def Growing (F : (ι → History) → ℝ≥0∞) : Prop :=
  ∀ ⦃r s : ι → History⦄, (∀ i, (r i).Sublist (s i)) → F r ≤ F s

def Recorded (x : ι → ℤ) (w : ι → List Move) (D : (ι → History) → ℝ≥0∞) : Prop :=
  ∀ (r : ι → History) (i : ι), Observed (x i) (w i) (fun p => D (Function.update r i p))

def missed (x : ι → ℤ) (w : ι → List Move) (r : ι → History) (i : ι) :=
  unobserved (x i) (w i) (r i)

variable {x : ι → ℤ} {w : ι → List Move} {D F : (ι → History) → ℝ≥0∞}

theorem missed_update (x : ι → ℤ) (w : ι → List Move) (r : ι → History) (i : ι)
    (p : History) : missed x w (Function.update r i p) =
      Function.update (missed x w r) i (unobserved (x i) (w i) p) := by
  ext1 j
  by_cases h : j = i <;> simp [missed,h]

theorem Growing.coordinate (h : Growing F) (r : ι → History) (i : ι) :
    Increasing (fun p => F (Function.update r i p)) := by
  intro p q hp
  apply h
  intro j
  by_cases hji : j = i <;> simp [hji,hp]

theorem Growing.marginal (h : Growing F) (μ : ι → Measure History) (S : Finset ι) :
    Growing (lmarginal μ S F) := by
  intro r s hrs
  apply lintegral_mono
  intro y
  apply h
  intro j
  by_cases hj : j ∈ S <;> simp [Function.updateFinset_def,hj,hrs j]

variable [Fintype ι]

def panelLaw (B : Box) (t : ι → ℝ≥0) : Measure (ι → History) :=
  Measure.pi (fun i => historyLaw B (t i))

instance (B : Box) (t : ι → ℝ≥0) : IsProbabilityMeasure (panelLaw B t) := by
  unfold panelLaw
  infer_instance

private theorem remove (B : Box) (t : ι → ℝ≥0) (h : Recorded x w D) (hf : Growing F)
    (S : Finset ι) :
    (∫⁻ r, F (missed x w r) * D r ∂panelLaw B t) ≤
      ∫⁻ r, lmarginal (fun i => historyLaw B (t i)) S F (missed x w r) * D r ∂panelLaw B t := by
  let μ i := historyLaw B (t i)
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    refine ih.trans ?_
    apply lintegral_le_of_lmarginal_le {i} (measurable_of_countable _) (measurable_of_countable _)
    rw [lmarginal_singleton,lmarginal_singleton]
    intro r
    dsimp only
    have he (p : History) :
        lmarginal μ (insert i S) F (missed x w (Function.update r i p)) =
          lmarginal μ (insert i S) F (missed x w r) := by
      rw [missed_update,lmarginal_update_of_mem μ (Finset.mem_insert_self i S)]
    change (∫⁻ p, lmarginal μ S F (missed x w (Function.update r i p)) *
      D (Function.update r i p) ∂μ i) ≤ ∫⁻ p, lmarginal μ (insert i S) F
        (missed x w (Function.update r i p)) * D (Function.update r i p) ∂μ i
    simp_rw [he,missed_update]
    rw [lintegral_const_mul _ (measurable_of_countable _),
      lmarginal_insert _ (measurable_of_countable _) hi]
    exact integral B (t i) (h r i) ((hf.marginal μ S).coordinate (missed x w r) i)

/-- Joint comparison on any finite sequence of independent panels.  The
test can involve the whole sequence, including a total score constraint. -/
theorem panels (B : Box) (t : ι → ℝ≥0) (h : Recorded x w D) (hf : Growing F) :
    (∫⁻ r, F (missed x w r) * D r ∂panelLaw B t) ≤
      (∫⁻ r, F r ∂panelLaw B t) * (∫⁻ r, D r ∂panelLaw B t) := by
  have H := remove B t h hf Finset.univ
  simp only [lmarginal_univ] at H
  rwa [lintegral_const_mul _ (measurable_of_countable D)] at H

end Exposure

end Response

end
end KPZ
