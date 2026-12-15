module

public import KPZ.ObservedPaths.Projection
public import KPZ.ObservedPaths.MeasurableCosts

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

open BoxBounds (clocksAt)
open RealMotion (Sound)
open Response.Marks (Tame level)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {G : Finset (Cut N)}

/-- The exterior may include the input profile and auxiliary independent data.
The middle interval has its own independent copy of `process`. -/
structure Outside (μ : Measure X) where
  target : X → ℤ
  reward : X → ℤ → ℝ
  earlier : X → Slice
  later : X → Slice
  measurable_target : Measurable target
  measurable_reward : Measurable reward
  earlier_law : ∃ s, MeasurePreserving earlier μ (clocks s)
  later_law : ∃ t, MeasurePreserving later μ (clocks t)

namespace Outside

def pay (d : Outside μ) (x : X) :=
  prices (d.target x) (d.earlier x) (d.later x) (d.reward x)

def observe (d : Outside μ) (N : ℝ≥0) := observedData d.pay N

def path (d : Outside μ) (N : ℝ≥0) (m : X × Timeline) :=
  Transit (d.target m.1) (d.reward m.1) (d.earlier m.1) (clocksAt m.2 N) (d.later m.1)

def avoiding (d : Outside μ) (G : Finset (Cut N))
    (D : X × Observation N → (G → ℤ) → ℕ → Prop) : Set (X × Timeline) :=
  {m | ∃ p w q y u, d.path N m p w q ∧ Route G (D (d.observe N m)) m.2 y u ∧
    Apart (endpoint (d.target m.1) p) w y u (clocksAt m.2 N)}

structure Valid (d : Outside μ) (m : X × Timeline) : Prop where
  earlier : Tame (level (d.earlier m.1)) (d.earlier m.1)
  later : Tame (level (d.later m.1)) (d.later m.1)
  middle : Sound (clocksAt m.2)

omit [IsProbabilityMeasure μ] in
theorem exterior (d : Outside μ) : Exterior d.pay := by
  obtain ⟨s,h⟩ := d.earlier_law
  obtain ⟨t,g⟩ := d.later_law
  exact exterior_prices d.measurable_target h.measurable g.measurable d.measurable_reward

theorem valid (d : Outside μ) : ∀ᵐ m ∂μ.prod process, d.Valid m := by
  obtain ⟨s,h⟩ := d.earlier_law
  obtain ⟨t,g⟩ := d.later_law
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
    (h.quasiMeasurePreserving.ae (Marks.tame s)),
    measurePreserving_fst.quasiMeasurePreserving.ae
    (g.quasiMeasurePreserving.ae (Marks.tame t)),
    measurePreserving_snd.quasiMeasurePreserving.ae RealMotion.sound] with m ha hb hc
  exact ⟨ha,hb,hc⟩

theorem observation (d : Outside μ) (N : ℝ≥0) :
    ∀ᵐ m ∂μ.prod process, ∃ p w q, d.path N m p w q ∧
      ∀ s : Cut N, ∃ u, Before (endpoint (d.target m.1) p) w (clocksAt m.2 s.val) u ∧
        (d.observe N m).2 s = (endpoint (d.target m.1) p,key u) := by
  filter_upwards [d.valid] with m h
  obtain ⟨p,w,q,hh,hw⟩ := restriction_exists (d.target m.1) (d.reward m.1) h.earlier
    (h.middle.consistent _) (finiteDepth h.middle N) h.later
  refine ⟨p,w,q,hh,fun s => ?_⟩
  obtain ⟨u,hu⟩ := before_exists h.middle hh.middle (show (s.val:ℝ) ≤ N from s.property)
  exact ⟨u,hu,record_eq hw hu⟩

theorem same (d : Outside μ) (D : X × Observation N → (G → ℤ) → ℕ → Prop) :
    (d.avoiding G D).indicator (1 : X × Timeline → ℝ≥0∞) =ᵐ[μ.prod process]
      (event d.pay G D).indicator 1 := by
  filter_upwards [d.valid] with m h
  have he : m ∈ d.avoiding G D ↔ m ∈ event d.pay G D := by
    constructor
    · rintro ⟨p,w,q,y,u,hp,hu,ha⟩
      exact ⟨_,_,y,u,Transit.wins hp h.earlier h.later (h.middle.consistent _)
        (finiteDepth h.middle _),hu,ha⟩
    rintro ⟨x,w,y,u,hw,hu,ha⟩
    obtain ⟨p,v,q,hh,hv⟩ := restriction_exists (d.target m.1) (d.reward m.1) h.earlier
      (h.middle.consistent _) (finiteDepth h.middle N) h.later
    obtain ⟨rfl,rfl⟩ := hv.unique hw
    exact ⟨p,v,q,y,u,hh,hu,ha⟩
  by_cases hm : m ∈ d.avoiding G D
  · rw [Set.indicator_of_mem hm,Set.indicator_of_mem (he.mp hm)]
  rw [Set.indicator_of_notMem hm,Set.indicator_of_notMem (mt he.mpr hm)]

/-- Lemma 22.1 with the leftmost optimizer chosen on the entire interval
from the target to the terminal reward, including both exterior pieces. -/
theorem lemma_22_1 (d : Outside μ) (S : X × Observation N → G → Set ℤ)
    (b : X × Observation N → ℝ) (hS : ∀ i y, MeasurableSet {a | y ∈ S a i})
    (hb : Measurable b) :
    condLExp (MeasurableSpace.comap (d.observe N) inferInstance) (μ.prod process)
      ((d.avoiding G (prescription S b)).indicator 1) ≤ᵐ[μ.prod process]
        fun m => fresh G (prescription S b (d.observe N m)) :=
  (condLExp_congr_ae (d.same (prescription S b))).le.trans
    (ObservedPaths.lemma_22_1 μ d.exterior S b hS hb)

end Outside

end
end KPZ.ObservedPaths
