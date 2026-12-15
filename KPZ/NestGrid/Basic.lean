module

public import KPZ.Response.AnnulusGrid
public import KPZ.Response.SlopeBox

@[expose] public section

namespace KPZ.Response.Coordinates.Nest

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration

def frame (Q : ℝ) (r : ℝ≥0) (z : Tile) : Coarse.Frame :=
  ⟨6*r, z.2, z.1-3*(r:ℝ), z.1+3*(r:ℝ), window z.2 ⌈Q*spatialWidth r⌉₊⟩

def box (Q : ℝ) (r : ℝ≥0) (z : Tile) :=
  rectangle (z.1-6*(r:ℝ)) (z.1+6*(r:ℝ)) (frame Q r z).D

def probe (Q C : ℝ) (r N : ℝ≥0) (e : Experiment) (S : Set ℝ) (T : Tile → Set Input) :=
  Coarse.screened (frame Q r) S (C*beta (6*r)) (Annulus.objective e.A N)
    (Annulus.objective e.B N) T

structure ProbeGrid (Q C : ℝ) (r N : ℝ≥0) (e : Experiment) (M : ℝ≥0∞) where
  S : Set ℝ
  countable : S.Countable
  centers : Finset Tile
  T : Tile → Set Input
  pick : Center → Tile
  chosen : ∀ c : Center, 64*(r:ℝ) ≤ c.2 → 64*(r:ℝ) ≤ N-c.2 → c.1 ∈ Truncation.sites N →
    pick c ∈ centers ∧ |((pick c).1:ℝ)-c.2| ≤ r/8 ∧ |((pick c).2:ℝ)-c.1| ≤ spatialWidth r
  ready : ∀ z ∈ centers, (frame Q r z).Ready S N
  tiles : ∀ z ∈ centers, (frame Q r z).tiles ⊆ box Q r z
  test : ∀ z ∈ centers, Coarse.Test (frame Q r z) (T z) (1/10)
  measurable : ∀ z ∈ centers, MeasurableSet (probe Q C r N e S T z)
  second : ∀ ⦃s⦄, s ⊆ centers → ∀ ⦃U⦄, MeasurableSet U →
    (∀ z ∈ s, Depends (box Q r z)ᶜ U) →
    Coarse.moment s U (probe Q C r N e S T) 2 ≤ M * law U

theorem ProbeGrid.inside {Q C : ℝ} {r N : ℝ≥0} {e : Experiment} {M : ℝ≥0∞}
    (g : ProbeGrid Q C r N e M) (z : Tile) (hz : z ∈ g.centers) :
    0 ≤ z.1-6*(r:ℝ) ∧ z.1+6*(r:ℝ) ≤ N := by
  have hl := (g.ready z hz).lo
  have hu := (g.ready z hz).hi
  norm_num [Coarse.Frame.low, Coarse.Frame.top, frame] at hl hu
  constructor <;> linarith [r.coe_nonneg]

end
end KPZ.Response.Coordinates.Nest
