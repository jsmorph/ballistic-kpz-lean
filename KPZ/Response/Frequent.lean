module

public import KPZ.Response.PairedTrials
public import KPZ.Response.AllFillings

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open Trials

variable {Ω : Type} {M : ℕ}

/-- At most one test in b fails. -/
def Frequent (b : ℕ) (T : Fin M → Set Ω) :=
  {p | b * total (fun i => (T i)ᶜ) p ≤ M}

theorem frequent_measurable [MeasurableSpace Ω] (b : ℕ) {T : Fin M → Set Ω}
    (ht : ∀ i, MeasurableSet (T i)) : MeasurableSet (Frequent b T) :=
  measurableSet_le (measurable_const.mul (measurable_total (fun i => (ht i).compl)))
    measurable_const

private theorem combine {u v : Fin M → Set Sample} {E R G P : Fin M → Set Points}
    {p : Points} (hu : p.1 ∈ Frequent 40 u) (hv : p.2 ∈ Frequent 40 v)
    (he : p ∈ Frequent 100 E) (hr : p ∈ Frequent 100 R) (hg : p ∈ Frequent 100 G)
    (h : ∀ i, p ∈ E i → p ∈ R i → p ∈ G i → p.1 ∈ u i → p.2 ∈ v i → p ∈ P i) :
    p ∈ Frequent 10 P := by
  have hm : total (fun i => (P i)ᶜ) p ≤
      total (fun i => (u i)ᶜ) p.1 + total (fun i => (v i)ᶜ) p.2 +
        total (fun i => (E i)ᶜ) p + total (fun i => (R i)ᶜ) p + total (fun i => (G i)ᶜ) p := by
    simp only [total,Finset.card_filter,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    specialize h i
    grind
  simp only [Frequent,Set.mem_ofPred_eq] at *
  omega

namespace Trial

variable {N : ℝ≥0} {C L r : ℝ} {e f : Experiment} {t : Fin M → Trial N C}
  {s₁ s₂ : Set Sample} {u v : Fin M → Set Sample} {R : Fin M → Set Points}

def intervals (a : Trial N C) := a.inner ∩ a.outer

def regular (t : Fin M → Trial N C) (R : Fin M → Set Points) (r : ℝ) :=
  Frequent 100 (fun i => (t i).intervals) ∩ Frequent 100 R ∩
  Frequent 100 (fun i => (t i).guarded r)

theorem regular_measurable (t : Fin M → Trial N C) (hr : ∀ i, MeasurableSet (R i)) (r : ℝ) :
    MeasurableSet (regular t R r) :=
  ((frequent_measurable 100 (fun i => (t i).inner_measurable.inter
    (t i).outer_measurable)).inter (frequent_measurable 100 hr)).inter
      (frequent_measurable 100 (fun i => (t i).guarded_measurable r))

/-- The usable conclusions of the local estimates, the two one-system
meeting tests and the test R for the four rows. -/
structure Geometry (e f : Experiment) (L r : ℝ) (t : Fin M → Trial N C) (s₁ s₂ : Set Sample)
    (u v : Fin M → Set Sample) (R : Fin M → Set Points) : Prop where
  left : s₁ ⊆ Frequent 40 u
  right : s₂ ⊆ Frequent 40 v
  confined : ∀ᵐ p ∂pairLaw N, p ∈ s₁ ×ˢ s₂ → ∀ i, p ∈ (t i).intervals →
    Originals e f N L (t i).window p
  matching : ∀ᵐ p ∂pairLaw N, p ∈ s₁ ×ˢ s₂ → ∀ i, p ∈ (t i).intervals →
    p ∈ R i → p.1 ∈ u i → p.2 ∈ v i →
    2*r ≤ (t i).change.ν.real {x | (t i).forces e f L p x}

theorem Geometry.safe (h : Geometry e f L r t s₁ s₂ u v R) :
    ∀ᵐ p ∂pairLaw N, p ∈ s₁ ×ˢ s₂ → p ∈ regular t R r → p ∈ Trial.safe t e f L r := by
  filter_upwards [h.confined,h.matching,ae_all_iff.mpr (fun i => (t i).opportunity_of_forces
    e f L r)] with p hc hm ho hp hr
  exact ⟨hc hp,combine (P := fun i => (t i).opportunity e f L r)
    (h.left hp.1) (h.right hp.2) hr.1.1 hr.1.2 hr.2
    (fun i hi hR hg hu hv => ho i hi hg (hm hp i hi hR hu hv))⟩

end Trial

end Coordinates

end Response

end
end KPZ
