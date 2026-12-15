module

public import KPZ.Response.RowTrial

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

variable {S T : Set Tile} {p q : Points} {e f : Experiment} {N : ℝ≥0} {w : Window}
  {C L r : ℝ}

theorem SameOutside.replace (h : SameOutside S p q) (T : Set Tile) (z : Pair) :
    SameOutside S (Coordinates.replace T p z) (Coordinates.replace T q z) := by
  have hfill {y v : Input} (he : Set.EqOn y v Sᶜ) (u : Input) :
      Set.EqOn (fill T y u) (fill T v u) Sᶜ := by
    intro i hi
    by_cases ht : i ∈ T
    · rw [fill_inside ht,fill_inside ht]
    · rw [fill_outside ht,fill_outside ht,he hi]
  exact ⟨h.1,h.2.1,hfill h.2.2.1 z.1,hfill h.2.2.2 z.2⟩

/-- The conclusion of (plex-match) used in the choice of the radius.
All comparisons of exterior data here refer to the original pair. -/
def Aligned (e f : Experiment) (N : ℝ≥0) (L : ℝ) (w : Window) (p q : Points) :=
  Originals e f N L w q ∧ Originals e f N L w (exchange w.box q) ∧
  Stable e f N w p q ∧ Agree e f N w p.1 (exchange w.box q).2 ∧
    Agree e f N w (exchange w.box q).1 p.2

theorem Aligned.matching (h : Aligned e f N L w p q) : q ∈ matching e f N L w :=
  ⟨h.1,h.2.1,h.2.2.1.1.symm.trans h.2.2.2.1,h.2.2.2.2.trans h.2.2.1.2⟩

namespace Trial

variable (a : Trial N C) (e f : Experiment) (L : ℝ)

def forces (p : Points) (x : a.change.space) :=
  ∀ᵐ u ∂freshLaw, replace a.window.hole p u ∈ a.inner ∩ a.outer →
    Aligned e f N L a.window p (replace a.window.hole (a.change.act (p,x)) u)

def risk (p : Points) := a.change.ν.real {x | a.change.act (p,x) ∉ a.protect}

def guarded (r : ℝ) := a.protect ∩ {p | a.risk p ≤ r}

theorem guarded_measurable (r : ℝ) : MeasurableSet (a.guarded r) := by
  have hm := a.protect_measurable.compl.preimage a.change.measurable
  exact a.protect_measurable.inter (measurableSet_le
    (measurable_measure_prodMk_left (ν := a.change.ν) hm).ennreal_toReal measurable_const)

theorem forces_keeps : ∀ᵐ p ∂pairLaw N, p ∈ a.inner ∩ a.outer →
    ∀ x, a.forces e f L p x → a.change.act (p,x) ∈ a.protect → a.keeps e f L p x := by
  filter_upwards [passes_ae N a.window.hole a.inner_measurable.compl] with p hp hk x hx ht
  have h (u : Pair) :
      replace a.window.hole p u ∈ a.inner ↔
        replace a.window.hole (a.change.act (p,x)) u ∈ a.inner :=
    a.inner_fixed ((a.change.support p x).replace a.window.hole u)
  have hb (u : Pair) : replace a.window.hole p u ∈ a.outer :=
    (a.outer_fixed (sameOutside_replace a.window.hole p u)).mp hk.2
  refine ⟨⟨?_,ht⟩,?_⟩
  · refine hx.mono fun u hu => or_iff_not_imp_left.mpr fun h₀ => ?_
    exact (hu ⟨(h u).mpr (not_not.mp h₀),hb u⟩).matching
  · by_contra hns
    apply hp _ hk.1
    refine hx.mono fun u hu hi => ?_
    have hs := (hu ⟨hi,hb u⟩).2.2.1
    have hh := (sameOutside_replace a.window.hole (a.change.act (p,x)) u).stable e f N
    exact hns ⟨hs.1.trans hh.1.symm,hs.2.trans hh.2.symm⟩

theorem opportunity_of_forces (r : ℝ) :
    ∀ᵐ p ∂pairLaw N, p ∈ a.inner ∩ a.outer → p ∈ a.guarded r →
      2*r ≤ a.change.ν.real {x | a.forces e f L p x} → p ∈ a.opportunity e f L r := by
  filter_upwards [a.forces_keeps e f L] with p hp hi hg hf
  refine ⟨hi.1,⟨hi.2,hg.1⟩,?_⟩
  have hu : {x | a.forces e f L p x} ⊆ {x | a.keeps e f L p x} ∪
      {x | a.change.act (p,x) ∉ a.protect} :=
    fun x hx => or_iff_not_imp_right.mpr fun ht => hp hi x hx (not_not.mp ht)
  have hh : 2*r ≤ a.chance e f L p + a.risk p :=
    hf.trans ((measureReal_mono hu).trans (measureReal_union_le _ _))
  change r ≤ a.chance e f L p
  linarith only [hh,show a.risk p ≤ r from hg.2]

end Trial

end Coordinates

end Response

end
end KPZ
