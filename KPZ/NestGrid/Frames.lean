module

public import KPZ.NestGrid.Basic

@[expose] public section

namespace KPZ.Response.Coordinates.Nest

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration

variable {Q : ℝ} {r N : ℝ≥0} {z : Tile} {S : Set ℝ}

theorem frame_low (Q : ℝ) (r : ℝ≥0) (z : Tile) :
    (frame Q r z).low = z.1 - 15*(r:ℝ) := by
  norm_num [Coarse.Frame.low, frame]
  ring

theorem frame_top (Q : ℝ) (r : ℝ≥0) (z : Tile) :
    (frame Q r z).top = z.1 + 21*(r:ℝ) := by
  norm_num [Coarse.Frame.top, frame]
  ring

theorem frame_uniform (Q : ℝ) (r : ℝ≥0) : Coarse.Uniform (frame Q r) (6*r) := by
  refine ⟨fun _ => rfl, fun z => ?_⟩
  norm_num [frame]
  ring

theorem frame_fits (hQ : 100 ≤ Q) (hr : 0 < r) (z : Tile) :
    (frame Q r z).B ⊆ (frame Q r z).D := by
  have ht : r ≤ 6*r := le_mul_of_one_le_left r.coe_nonneg (by norm_num)
  have h₀ := spatialWidth_pos hr
  have h₁ := spatialWidth_pos (hr.trans_le ht)
  have h₂ := (div_le_div_iff₀ (NNReal.coe_pos.mpr (hr.trans_le ht)) h₁).mp
    (spatialWidth_ratio hr ht).1
  have h₃ : spatialWidth (6*r) ≤ 6 * spatialWidth r := by
    apply le_of_mul_le_mul_left _ (NNReal.coe_pos.mpr hr)
    norm_num at h₂
    linarith
  intro x hx
  apply Band.mem_window_of_real
  apply (Band.outer_bound h₁.le z.2 hx).trans
  apply le_trans _ (Nat.le_ceil _)
  linarith [mul_le_mul_of_nonneg_right hQ h₀.le]

theorem frame_tiles (hQ : 100 ≤ Q) (hr : 0 < r) (z : Tile) :
    (frame Q r z).tiles ⊆ box Q r z := by
  intro i hi
  refine ⟨(Int.floor_mono ?_).trans hi.1, hi.2.1.trans_le (Int.ceil_mono ?_),
    frame_fits hQ hr z hi.2.2⟩ <;> simp only [frame] <;> linarith [r.coe_nonneg]

theorem frame_ready (hQ : 100 ≤ Q) (hr : 0 < r) (hw : 1 ≤ spatialWidth r)
    (h₀ : 0 ∈ S) (hN : (N:ℝ) ∈ S) (hS : Annulus.times (frame Q r z) ⊆ S)
    (hl : 0 ≤ z.1 - 15*(r:ℝ)) (hu : z.1 + 21*(r:ℝ) ≤ N) :
    (frame Q r z).Ready S N := by
  have ht : r ≤ 6*r := le_mul_of_one_le_left r.coe_nonneg (by norm_num)
  refine ⟨Nat.le_floor ?_, frame_fits hQ hr z, by rwa [frame_low], by rwa [frame_top],
    ?_, ((frame_uniform Q r).full z).le, h₀, hN,
    hS (.inl rfl), hS (.inr (.inl rfl)), hS (.inr (.inr (.inl rfl))),
    hS (.inr (.inr (.inr (.inl rfl)))), fun _ h => hS (.inr (.inr (.inr (.inr h))))⟩
  · simpa [frame] using hw.trans (spatialWidth_mono hr ht)
  simp only [frame]
  linarith [r.coe_nonneg]

end
end KPZ.Response.Coordinates.Nest
