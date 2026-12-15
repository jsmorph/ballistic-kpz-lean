module

public import KPZ.NestGrid.Basic
public import KPZ.NestCylinder.Basic

@[expose] public section

namespace KPZ.Response.Coordinates.Nest

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration

def testBand (B : ℝ) (r : ℝ≥0) (z : Tile) := window z.2 ⌈B*spatialWidth r⌉₊

def Detects (B A ξ γ : ℝ) (r N : ℝ≥0) (e : Experiment) (z : Tile) (F : Set Input)
    (t a b : ℝ) (v : Option ℝ) : Prop :=
  (∃ k : ℤ, a = k) ∧ (∃ k : ℤ, b = k) ∧ a ≤ b ∧
    (b ≤ t-γ*r ∨ t+γ*r ≤ a) ∧ ∀ ⦃J⦄, J = e.A ∨ J = e.B →
    SliceFault N J a b (testBand B r z) (A*beta r) (2*ξ*beta r) v ⊆ F

def DetectsAt (B A ξ γ δ : ℝ) (r N : ℝ≥0) (e : Experiment) (z : Tile) (F : Set Input)
    (u : Option ℝ) : Prop :=
  ∀ t : ℝ, |(z.1:ℝ)-t| ≤ (r:ℝ)/8 →
    (u = none → ∀ a b : ℝ, t-4*(r:ℝ) ≤ a → (r:ℝ)/16 ≤ b-a → b ≤ t+4*(r:ℝ) →
      ∃ p q, a ≤ p ∧ q ≤ b ∧ Detects B A ξ γ r N e z F t p q none) ∧
    (∀ w ∈ u, ∃ p q, t-δ*r ≤ p ∧ q ≤ t ∧
      Detects B A ξ γ r N e z F t p q (some (w/20*spatialWidth r)))

end
end KPZ.Response.Coordinates.Nest
