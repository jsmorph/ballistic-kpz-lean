module

public import KPZ.NestGrid.Lattice

@[expose] public section

namespace KPZ.Response.Coordinates.Nest

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration
open scoped Classical

namespace Lattice

def degree (Q : ℝ) := (2*⌈2*(144:ℝ)⌉₊ + 1)*(2*⌈2*(2*Q+1)⌉₊ + 1)

variable {Q d x : ℝ} {r N : ℝ≥0} {s : Finset Tile}

private theorem nearby (hx : 2 ≤ x) {i j : ℤ}
    (h : |((i * ⌊x⌋ : ℤ):ℝ) - ((j * ⌊x⌋ : ℤ):ℝ)| ≤ d*x) :
    i ∈ window j ⌈2*d⌉₊ := by
  have hf : (0:ℝ) ≤ ⌊x⌋ := by linarith [step_large hx]
  rw [Int.cast_mul, Int.cast_mul, ← sub_mul, abs_mul, abs_of_nonneg hf] at h
  apply Band.mem_window_of_real
  apply le_trans _ (Nat.le_ceil _)
  apply le_of_mul_le_mul_right _ (show 0 < x by linarith)
  linarith [mul_le_mul_of_nonneg_left (step_large hx) (abs_nonneg ((i:ℝ)-j))]

private theorem linked (hQ : 100 ≤ Q) (hr : 16 ≤ (r:ℝ)) (hw : 2 ≤ spatialWidth r)
    {i j : Tile} (h : Coarse.Linked (frame Q r (embed r i)) (frame Q r (embed r j))) :
    j ∈ window i.1 ⌈2*(144:ℝ)⌉₊ ×ˢ window i.2 ⌈2*(2*Q+1)⌉₊ := by
  obtain ⟨hu,hv,hd⟩ := h
  apply Finset.mem_product.mpr
  constructor
  · apply nearby (by linarith : 2 ≤ (r:ℝ)/8)
    norm_num [frame,embed] at hu hv
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨z,h₁,h₂⟩ := Finset.not_disjoint_iff.mp hd
  have hx : |(z:ℝ) - (embed r i).2| ≤ ⌈Q*spatialWidth r⌉₊ := Ramp.window_iff.mp h₁
  have hy : |(z:ℝ) - (embed r j).2| ≤ ⌈Q*spatialWidth r⌉₊ := Ramp.window_iff.mp h₂
  apply nearby hw
  change |((embed r j).2:ℝ) - (embed r i).2| ≤ _
  rw [abs_sub_comm] at hy
  have ht : 0 ≤ Q*spatialWidth r := mul_nonneg (by linarith) (by linarith)
  linarith [Nat.ceil_lt_add_one ht, abs_sub_le ((embed r j).2:ℝ) z (embed r i).2]

theorem packed (hQ : 100 ≤ Q) (hr : 16 ≤ (r:ℝ)) (hw : 2 ≤ spatialWidth r)
    (hs : s ⊆ centers r N) : Coarse.Packed s (frame Q r) (degree Q) := by
  intro z hz
  obtain ⟨i,rfl⟩ := (mem (hs hz)).2.2
  let A := window i.1 ⌈2*(144:ℝ)⌉₊ ×ˢ window i.2 ⌈2*(2*Q+1)⌉₊
  have he : Coarse.neighbors s (frame Q r) (embed r i) ⊆ A.image (embed r) := by
    intro w h
    obtain ⟨hw',hl⟩ := Finset.mem_filter.mp h
    obtain ⟨j,rfl⟩ := (mem (hs hw')).2.2
    exact Finset.mem_image.mpr ⟨j, linked hQ hr hw hl, rfl⟩
  apply (Finset.card_le_card he).trans
  apply Finset.card_image_le.trans
  simp only [A, Finset.card_product, window_card, degree, le_refl]

end Lattice

end
end KPZ.Response.Coordinates.Nest
