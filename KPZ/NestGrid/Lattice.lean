module

public import KPZ.NestGrid.Frames
public import KPZ.Response.ProbeGrid

@[expose] public section

namespace KPZ.Response.Coordinates.Nest

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration
open scoped Classical

namespace Lattice

def embed (r : ℝ≥0) (i : Tile) : Tile :=
  (i.1 * ⌊(r:ℝ)/8⌋, i.2 * ⌊spatialWidth r⌋)

def pick (r : ℝ≥0) (c : Center) : Tile :=
  embed r (⌊c.2 / ⌊(r:ℝ)/8⌋⌋, ⌊(c.1:ℝ) / ⌊spatialWidth r⌋⌋)

def centers (r N : ℝ≥0) : Finset Tile :=
  (window 0 ⌈(N:ℝ)⌉₊ ×ˢ window 0 (⌊(N:ℝ)^4⌋₊ + ⌈spatialWidth r⌉₊)).filter fun z =>
    0 ≤ z.1-15*(r:ℝ) ∧ z.1+21*(r:ℝ) ≤ N ∧ ∃ i, embed r i = z

variable {r N : ℝ≥0} {c : Center} {x : ℝ}

theorem step_large (hx : 2 ≤ x) : x/2 ≤ ⌊x⌋ := by
  linarith [Int.lt_floor_add_one x]

theorem rounded (hx : 2 ≤ x) (y : ℝ) :
    |((⌊y / ⌊x⌋⌋ * ⌊x⌋ : ℤ) : ℝ) - y| ≤ x := by
  have h : (0:ℝ) < ⌊x⌋ := by linarith [step_large hx]
  have hl := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (y/⌊x⌋))
  have hu := (le_div_iff₀ h).mp (Int.floor_le (y/⌊x⌋))
  rw [Int.cast_mul]
  exact abs_le.2 ⟨by linarith [Int.floor_le x], by linarith⟩

theorem chosen (hr : 16 ≤ (r:ℝ)) (hw : 2 ≤ spatialWidth r) (c : Center)
    (hl : 64*(r:ℝ) ≤ c.2) (hu : 64*(r:ℝ) ≤ N-c.2) (hs : c.1 ∈ Truncation.sites N) :
    pick r c ∈ centers r N ∧ |((pick r c).1:ℝ)-c.2| ≤ r/8 ∧
      |((pick r c).2:ℝ)-c.1| ≤ spatialWidth r := by
  have ht : |((pick r c).1:ℝ)-c.2| ≤ r/8 :=
    rounded (by linarith : 2 ≤ (r:ℝ)/8) c.2
  have hx : |((pick r c).2:ℝ)-c.1| ≤ spatialWidth r := rounded hw c.1
  have hz := abs_le.mp ht
  have hl' : 0 ≤ (pick r c).1 - 15*(r:ℝ) := by linarith
  have hu' : (pick r c).1 + 21*(r:ℝ) ≤ N := by linarith
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hl', hu', ⟨_, rfl⟩⟩,ht,hx⟩
  · apply Band.mem_window_of_real
    rw [Int.cast_zero, sub_zero, abs_of_nonneg (by linarith)]
    exact le_trans (by linarith : ((pick r c).1:ℝ) ≤ N) (Nat.le_ceil _)
  apply Band.mem_window_of_real
  have h := Ramp.window_iff.mp hs
  rw [Nat.cast_add]
  linarith [abs_sub_le ((pick r c).2:ℝ) c.1 (↑(0:ℤ)), Nat.le_ceil (spatialWidth r)]

theorem mem {z : Tile} (h : z ∈ centers r N) :
    0 ≤ z.1-15*(r:ℝ) ∧ z.1+21*(r:ℝ) ≤ N ∧ ∃ i, embed r i = z :=
  (Finset.mem_filter.mp h).2

end Lattice

end
end KPZ.Response.Coordinates.Nest
