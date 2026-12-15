module

public import KPZ.Response.SplitReads

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Rings

def ClosedUnderInsertion (U : Set History) : Prop :=
  ∀ ⦃r s⦄, r.Sublist s → r ∈ U → s ∈ U

def disjoint (U V : Set History) : Set History :=
  {r | ∃ s ∈ U, ∃ t ∈ V, Separate r s t}

variable {U V : Set History} {r s t u : History}

theorem Separate.mono (h : Separate r s t) (hu : r.Sublist u) : Separate u s t := by
  induction hu generalizing s t with
  | slnil => exact h
  | cons a _ ih => exact .skip a (ih h)
  | cons_cons a _ ih =>
    cases h with
    | skip _ h => exact .skip a (ih h)
    | left _ h => exact .left a (ih h)
    | right _ h => exact .right a (ih h)

theorem disjoint_closed (U V : Set History) : ClosedUnderInsertion (disjoint U V) := by
  rintro _ _ h ⟨s,hs,t,ht,he⟩
  exact ⟨s,hs,t,ht,he.mono h⟩

theorem ClosedUnderInsertion.read (hu : ClosedUnderInsertion U) (a b : ℝ) (B : Box) :
    Increasing {x | Coordinates.read x a b B ∈ U} :=
  fun _ _ hx hy h => hu (hx.read_sublist hy h _ _ _)

/-- Product bound for two events witnessed by disjoint sets of ring occurrences
in a finite history.  The witnesses may use different occurrences at one site. -/
theorem history_bk (hu : ClosedUnderInsertion U) (hv : ClosedUnderInsertion V)
    (B : Box) (t : ℝ≥0) :
    historyLaw B t (disjoint U V) ≤ historyLaw B t U * historyLaw B t V := by
  have ht : MeasurePreserving (fun x => read x 0 t B) law (historyLaw B t) := by
    simpa [duration,Function.comp_def] using ((clocks_in _ B).comp (read_law 0 t))
  rw [← ht.measure_preimage (s := disjoint U V) MeasurableSet.of_discrete.nullMeasurableSet,
    ← ht.measure_preimage (s := U) MeasurableSet.of_discrete.nullMeasurableSet,
    ← ht.measure_preimage (s := V) MeasurableSet.of_discrete.nullMeasurableSet]
  apply le_trans _ (bk (hu.read 0 t B) (hv.read 0 t B))
  apply measure_mono_ae
  filter_upwards [regular] with x hx h
  obtain ⟨r,hr,w,hw,he⟩ := h
  obtain ⟨y,z,hy,hz,hx',hr',hw'⟩ := split_read (s := 0) (t := t) (B := B)
    hx t.coe_nonneg he
  exact ⟨(y,z),⟨hu hr' hr,hv hw' hw⟩,hy,hz,hx'.le⟩

def many (U : Set History) : ℕ → Set History
  | 0 => Set.univ
  | k+1 => disjoint U (many U k)

theorem many_closed (U : Set History) (k : ℕ) : ClosedUnderInsertion (many U k) := by
  cases k with
  | zero => exact fun _ _ _ _ => trivial
  | succ k => exact disjoint_closed _ _

theorem history_many (hu : ClosedUnderInsertion U) (B : Box) (t : ℝ≥0) (k : ℕ) :
    (historyLaw B t).real (many U k) ≤ (historyLaw B t).real U ^ k := by
  induction k with
  | zero => simp [many]
  | succ k ih =>
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (history_bk hu (many_closed U k) B t)
    rw [ENNReal.toReal_mul] at h
    rw [many,pow_succ']
    exact h.trans (mul_le_mul_of_nonneg_left ih measureReal_nonneg)

end Rings

end Coordinates

end Response

end
end KPZ
