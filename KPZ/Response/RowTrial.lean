module

public import KPZ.Response.ExteriorTests

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

/-- A randomized change of the clocks on the four rows.  The support
lies outside the holes.  The exterior output uses only exterior data. -/
structure Change (N : ℝ≥0) (C : ℝ) (w : Window) where
  rows : Set Tile
  disjoint : rows ⊆ w.holeᶜ
  space : Type
  [meas : MeasurableSpace space]
  ν : Measure space
  [prob : IsProbabilityMeasure ν]
  act : Points × space → Points
  measurable : Measurable act
  density : ((pairLaw N).prod ν).map act ≤ ENNReal.ofReal C • pairLaw N
  support : ∀ p x, SameOutside rows p (act (p,x))
  local_change : ∀ ⦃p q⦄, SameOutside w.hole p q →
    ∀ x, SameOutside w.hole (act (p,x)) (act (q,x))

attribute [instance] Change.meas Change.prob

variable {N : ℝ≥0} {C L δ r : ℝ} {w : Window}

theorem Change.ae (a : Change N C w) {P : Points → Prop} (h : ∀ᵐ p ∂pairLaw N, P p) :
    ∀ᵐ p ∂pairLaw N, ∀ᵐ x ∂a.ν, P (a.act (p,x)) := by
  have hq : QuasiMeasurePreserving a.act ((pairLaw N).prod a.ν) (pairLaw N) :=
    ⟨a.measurable.aemeasurable,(Measure.absolutelyContinuous_of_le a.density).trans
      Measure.smul_absolutelyContinuous⟩
  exact Measure.ae_ae_of_ae_prod (hq.ae h)

/-- The interval tests inside and outside the central time interval and
the four-row tests needed by larger radii. -/
structure Trial (N : ℝ≥0) (C : ℝ) where
  window : Window
  change : Change N C window
  inner : Set Points
  outer : Set Points
  protect : Set Points
  inner_measurable : MeasurableSet inner
  outer_measurable : MeasurableSet outer
  protect_measurable : MeasurableSet protect
  invariant : Invariant window.box inner
  inner_fixed : Outside change.rows inner
  outer_fixed : Outside window.hole outer
  protect_fixed : Outside window.hole protect

namespace Trial

variable (a : Trial N C) (e f : Experiment) (L : ℝ)

def passed := passes a.window.hole (a.innerᶜ ∪ matching e f N L a.window)

def good := success a.window.hole a.inner (matching e f N L a.window)

/-- The event K in (plex-opportunity). -/
def keeps (p : Points) (x : a.change.space) :=
  a.change.act (p,x) ∈ a.passed e f L ∩ a.protect ∧
    Stable e f N a.window p (a.change.act (p,x))

def chance (p : Points) := a.change.ν.real {x | a.keeps e f L p x}

/-- The part of the opportunity event determined outside the holes. -/
def available (r : ℝ) := a.outer ∩ a.protect ∩ {p | r ≤ a.chance e f L p}

def opportunity (r : ℝ) := a.inner ∩ a.available e f L r

theorem passed_measurable : MeasurableSet (a.passed e f L) :=
  passes_measurable _ (a.inner_measurable.compl.union (matching_measurable e f N L a.window))

theorem good_measurable : MeasurableSet (a.good e f L) :=
  a.inner_measurable.inter (a.passed_measurable e f L)

theorem keeps_measurable :
    MeasurableSet {u : Points × a.change.space | a.keeps e f L u.1 u.2} :=
  (((a.passed_measurable e f L).inter a.protect_measurable).preimage a.change.measurable).inter
    ((stable_measurable e f N a.window).preimage (measurable_fst.prodMk a.change.measurable))

theorem chance_measurable : Measurable (a.chance e f L) :=
  (measurable_measure_prodMk_left (ν := a.change.ν) (a.keeps_measurable e f L)).ennreal_toReal

theorem opportunity_measurable (r : ℝ) : MeasurableSet (a.opportunity e f L r) :=
  a.inner_measurable.inter ((a.outer_measurable.inter a.protect_measurable).inter
    (measurableSet_le measurable_const (a.chance_measurable e f L)))

theorem good_matching :
    ∀ᵐ p ∂pairLaw N, p ∈ a.good e f L → p ∈ matching e f N L a.window :=
  success_ae N _ a.inner_measurable (matching_measurable e f N L a.window)

theorem chance_eq {p q : Points} (h : SameOutside a.window.hole p q) :
    a.chance e f L p = a.chance e f L q := by
  unfold chance
  congr 1
  ext x
  have hx := a.change.local_change h x
  exact and_congr (and_congr (hx.passes_iff _) (a.protect_fixed hx)) (h.stable_iff hx e f N)

theorem available_fixed (r : ℝ) : Outside a.window.hole (a.available e f L r) :=
  (a.outer_fixed.inter a.protect_fixed).inter fun _ _ h =>
    iff_of_eq (congrArg (r ≤ ·) (a.chance_eq e f L h))

theorem good_invariant : Invariant a.window.box (a.good e f L) :=
  a.invariant.success_event (matching_invariant e f N L a.window) _

end Trial

end Coordinates

end Response

end
end KPZ
