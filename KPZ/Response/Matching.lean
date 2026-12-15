module

public import KPZ.Response.WindowData
public import KPZ.Response.BulkPair

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

def Originals (e f : Experiment) (N : ℝ≥0) (L : ℝ) (w : Window) (p : Points) :=
  Within e N L w p.1 ∧ Within f N L w p.2

def Ready (N : ℝ≥0) (w : Window) (p : Points) :=
  WellCut N w p.1 ∧ WellCut N w p.2

theorem ready_ae (N : ℝ≥0) (w : Window) : ∀ᵐ p ∂pairLaw N, Ready N w p :=
  (Measure.quasiMeasurePreserving_fst.ae (wellCut_ae N w)).and
    (Measure.quasiMeasurePreserving_snd.ae (wellCut_ae N w))

/-- Four-assignment test J in (plex-G). -/
def matching (e f : Experiment) (N : ℝ≥0) (L : ℝ) (w : Window) :=
  {p | Originals e f N L w p ∧ Originals e f N L w (exchange w.box p) ∧
      Agree e f N w p.1 (exchange w.box p).2 ∧ Agree e f N w (exchange w.box p).1 p.2}

theorem originals_measurable (e f : Experiment) (N : ℝ≥0) (L : ℝ) (w : Window) :
    MeasurableSet {p | Originals e f N L w p} :=
  ((within_measurable e N L w).preimage measurable_fst).inter
    ((within_measurable f N L w).preimage measurable_snd)

theorem matching_measurable (e f : Experiment) (N : ℝ≥0) (L : ℝ) (w : Window) :
    MeasurableSet (matching e f N L w) := by
  have h := originals_measurable e f N L w
  have ha := agree_measurable e f N w
  have hm := measurable_exchange w.box
  exact h.inter ((h.preimage hm).inter ((ha.preimage (measurable_fst.prodMk hm.snd)).inter
    (ha.preimage (hm.fst.prodMk measurable_snd))))

theorem matching_invariant (e f : Experiment) (N : ℝ≥0) (L : ℝ) (w : Window) :
    Invariant w.box (matching e f N L w) := by
  intro p
  simp only [matching,Set.mem_ofPred_eq,exchange_twice]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩,fun h => ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩⟩

variable {e f : Experiment} {N : ℝ≥0} {L δ : ℝ} {w : Window} {p q : Points}

theorem matching_weights (hL : 0 ≤ L) (hp : Ready N w p) (hq : Ready N w (exchange w.box p))
    (hm : p ∈ matching e f N L w) :
    observed e N L p.1 = observed f N L (exchange w.box p).2 ∧
    observed e N L (exchange w.box p).1 = observed f N L p.2 :=
  ⟨hm.2.2.1.observed_eq hp.1 hq.2 hL
    ((fill_eqOn w.box p.2.2 p.1.2).symm.mono w.subset) hm.1.1 hm.2.1.2,
    hm.2.2.2.observed_eq hq.1 hp.2 hL
      ((fill_eqOn w.box p.1.2 p.2.2).mono w.subset) hm.2.1.1 hm.1.2⟩

def Masked (L : ℝ) (a : Experiment.Bulk (markedLaw N) e N δ) :=
  ∃ m : Center → ℝ, ∀ p, a.X p = m p.1 * (observed e N L p).1 ∧
    a.Y p = m p.1 * (observed e N L p).2

theorem clipped_masked {n : ℝ≥0} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hm : Experiment.weightMass N (e.discarded n L) ≤ ENNReal.ofReal δ) :
    Masked L (Experiment.clippedBulk (site_law N) hL hδ hm) := by
  refine ⟨fun c : Center => if c.1 ∈ Truncation.sites n then 1 else 0,fun p => ?_⟩
  by_cases h : p.1.1 ∈ Truncation.sites n <;>
    simp [Experiment.clippedBulk,Experiment.clipX,Experiment.clipY,site,h,observed]

variable {a : Experiment.Bulk (markedLaw N) e N δ} {b : Experiment.Bulk (markedLaw N) f N δ}

theorem matching_sign (ha : Masked L a) (hb : Masked L b) (hL : 0 ≤ L) (w : Window) :
    ∀ᵐ p ∂pairLaw N, p ∈ matching e f N L w → a.H b (exchange w.box p) = -a.H b p := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨k,hk⟩ := hb
  filter_upwards [ready_ae N w,(exchange_law N w.box).quasiMeasurePreserving.ae
    (ready_ae N w)] with p hp hq h
  obtain ⟨h₁,h₂⟩ := matching_weights hL hp hq h
  simp only [Experiment.Bulk.H,(hm _).1,(hm _).2,(hk _).1,(hk _).2,
    exchange_first,exchange_second,h₁,h₂]
  ring

def Stable (e f : Experiment) (N : ℝ≥0) (w : Window) (p q : Points) : Prop :=
  Agree e e N w p.1 q.1 ∧ Agree f f N w p.2 q.2

theorem stable_measurable (e f : Experiment) (N : ℝ≥0) (w : Window) :
    MeasurableSet {pq : Points × Points | Stable e f N w pq.1 pq.2} :=
  ((agree_measurable e e N w).preimage (measurable_fst.fst.prodMk measurable_snd.fst)).inter
    ((agree_measurable f f N w).preimage (measurable_fst.snd.prodMk measurable_snd.snd))

theorem Stable.weight (h : Stable e f N w p q) (ha : Masked L a) (hb : Masked L b)
    (hL : 0 ≤ L) (hp : Ready N w p) (hq : Ready N w q)
    (hc : Originals e f N L w p) (hd : Originals e f N L w q)
    (hi : SameOutside w.holeᶜ p q) : a.W b q = a.W b p := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨k,hk⟩ := hb
  obtain ⟨hc₁,hc₂,hi₁,hi₂⟩ := hi
  rw [compl_compl] at hi₁ hi₂
  have h₁ := h.1.observed_eq hp.1 hq.1 hL hi₁ hc.1 hd.1
  have h₂ := h.2.observed_eq hp.2 hq.2 hL hi₂ hc.2 hd.2
  simp only [Experiment.Bulk.W,(hm _).1,(hm _).2,(hk _).1,(hk _).2,hc₁,hc₂,h₁,h₂]

end Coordinates

end Response

end
end KPZ
