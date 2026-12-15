module

public import KPZ.Response.GeometryWitness
public import KPZ.Response.EncounterMass
public import KPZ.Response.SlopeBox

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration
open Response.Coordinates

def Close (J : Prizes) (z : ℤ) (p : Marks.Slices) (L R : ℝ) : Prop :=
  ∀ x y k, Allowed z x y k → ↑(J.free (KPZ.join p) - 5*L) ≤ J.optionScore x y k p →
    |(x:ℝ)-z| ≤ R ∧ |(y:ℝ)-z| ≤ R

structure Bulk (e : Experiment) (n N : ℝ≥0) (ρ τ L : ℝ) (q : Sample) : Prop where
  start : (n:ℝ)^(1-ρ/8) ≤ q.1.2
  stop : q.1.2 ≤ (N:ℝ)/2
  site : q.1.1 ∈ Truncation.sites n
  geometry : ∀ {S : Set ℝ}, Annulus.Sampled S q.2 → -q.1.2 ∈ S → 0 ∈ S →
    (N:ℝ)-q.1.2 ∈ S → Geometry.Witnesses e N q.1 q.2 L ∧
      ∀ ⦃J⦄, J = e.A ∨ J = e.B → Geometry.Maximal J N q.1 q.2 L ∧
        Close J q.1.1 (cuts N q) L (τ*spatialWidth (n^(1-ρ/2)))

end
end KPZ.Encounter
