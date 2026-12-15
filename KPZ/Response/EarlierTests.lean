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

open Trials

namespace Trial

variable {N : ℝ≥0} {C L r δ : ℝ} {p : Points} {e f : Experiment}
  {x : Experiment.Bulk (markedLaw N) e N δ} {y : Experiment.Bulk (markedLaw N) f N δ}
  {a b : Trial N C}

/-- A smaller trial exchanges and changes clocks inside the holes of the
earlier trial.  The protection test checks the affected rows on both inputs. -/
structure Earlier (a b : Trial N C) : Prop where
  exchange : b.window.box ⊆ a.window.hole
  change : b.change.rows ⊆ a.window.hole
  invariant : Invariant b.window.box a.inner
  protect : ∀ ⦃u v⦄, SameOutside b.change.rows u v → u ∈ b.protect →
    v ∈ b.protect → (v ∈ a.inner ↔ u ∈ a.inner)

theorem Earlier.good (h : Earlier a b) (e f : Experiment) (L : ℝ) :
    Invariant b.window.box (a.good e f L) := h.invariant.inner h.exchange _

theorem Earlier.unchanged (h : Earlier a b) {z : b.change.space}
    (hp : p ∈ b.opportunity e f L r) (hk : b.keeps e f L p z) :
    (b.change.act (p,z) ∈ a.good e f L ↔ p ∈ a.good e f L) ∧
    (b.change.act (p,z) ∈ a.opportunity e f L r ↔ p ∈ a.opportunity e f L r) := by
  have hs := b.change.support p z
  have ht := (hs.mono h.change).symm
  have hi := h.protect hs hp.2.1.2 hk.1.2
  exact ⟨and_congr hi (ht.passes_iff _),and_congr hi (a.available_fixed e f L r ht)⟩

theorem keeps_weight (a : Trial N C) (hx : Masked L x) (hy : Masked L y) (hL : 0 ≤ L) :
    ∀ᵐ p ∂pairLaw N, p ∈ a.opportunity e f L r → Originals e f N L a.window p →
      ∀ᵐ z ∂a.change.ν, a.keeps e f L p z →
        a.change.act (p,z) ∈ a.good e f L ∧ x.W y (a.change.act (p,z)) = x.W y p := by
  filter_upwards [ready_ae N a.window,a.change.ae (ready_ae N a.window),
    a.change.ae (a.good_matching e f L)] with p hp hq hm ho hc
  filter_upwards [hq,hm] with z hz hj hk
  have hs := a.change.support p z
  have hg : a.change.act (p,z) ∈ a.good e f L :=
    ⟨(a.inner_fixed hs).mp ho.1,hk.1.1⟩
  exact ⟨hg,hk.2.weight hx hy hL hp hz hc (hj hg).1 (hs.mono a.change.disjoint)⟩

variable {ι : Type} [LinearOrder ι] {t : ι → Trial N C} {U : Set Points}

theorem swaps (ht : ∀ j i, j < i → Earlier (t j) (t i))
    (hx : Masked L x) (hy : Masked L y) (hL : 0 ≤ L) :
    Swaps (pairLaw N) (fun i => (t i).good e f L) (x.H y) := by
  intro i
  refine ⟨exchange (t i).window.box,exchange_law N _,?_⟩
  filter_upwards [(t i).good_matching e f L,matching_sign hx hy hL (t i).window]
    with p hm hs
  refine ⟨fun j hj => ?_,fun hp => hs (hm hp)⟩
  rcases hj.eq_or_lt with rfl|h
  · exact (t j).good_invariant e f L p
  · exact (ht j i h).good e f L p

theorem changes (ht : ∀ j i, j < i → Earlier (t j) (t i))
    (hx : Masked L x) (hy : Masked L y) (hL : 0 ≤ L)
    (hu : ∀ p ∈ U, ∀ i, p ∈ (t i).opportunity e f L r → Originals e f N L (t i).window p) :
    Changes (pairLaw N) (fun i => (t i).good e f L)
      (fun i => (t i).opportunity e f L r) U (x.W y) C r := by
  intro i
  let a := (t i).change
  refine ⟨a.space,a.meas,a.ν,a.prob,a.act,a.measurable,a.density,?_⟩
  filter_upwards [(t i).keeps_weight (r := r) hx hy hL] with p hk hp
  have h := hp.2.2.2
  refine h.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hk hp.2 (hu p hp.1 i hp.2)] with z hz he
  exact ⟨(hz he).1,(hz he).2,fun j hj => (ht j i hj).unchanged hp.2 he⟩

end Trial

end Coordinates

end Response

end
end KPZ
