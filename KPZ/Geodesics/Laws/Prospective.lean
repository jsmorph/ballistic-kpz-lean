module

public import KPZ.Geodesics.Laws.Vertices

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Laws

open Intrinsic Intervals Interpolation Fields Calibration
open KPZDirectedLandscape.FieldProbability

variable {W A : ℕ → ℝ} {k : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T : ℝ≥0}
  {i j o : ℤ} {n m : ℕ} {ρ : Timeline} {w α : ℝ}
  {q : R4up} {v : Vertex} {l : ℤ}

def lifted (e : WithBot ℕ) : ℝ := (e.unbotD 0:ℕ)

def clipped (e : WithBot ℕ) := max 0 (lifted e-1)

theorem lifted_mono : Monotone lifted := by
  intro a b h
  cases a using WithBot.recBotCoe with
  | bot => simp [lifted]
  | coe i =>
    cases b using WithBot.recBotCoe with
    | bot => exact (WithBot.not_coe_le_bot i h).elim
    | coe j => exact Nat.cast_le.mpr (WithBot.coe_le_coe.mp h)

theorem clipped_mono : Monotone clipped :=
  fun _ _ h => max_le_max le_rfl (sub_le_sub (lifted_mono h) le_rfl)

theorem clipped_succ (e : WithBot ℕ) : clipped (e+1) = lifted e := by
  cases e using WithBot.recBotCoe with
  | bot => norm_num [clipped,lifted]
  | coe i =>
    rw [← WithBot.coe_one,← WithBot.coe_add]
    simp only [clipped,lifted,WithBot.unbotD_coe,Nat.cast_add,Nat.cast_one,
      add_sub_cancel_right,max_eq_right (Nat.cast_nonneg _)]

theorem clipped_eq (u v w : WithBot ℕ) :
    clipped (max (max u (v+1)) w) = max (lifted v) (max (lifted u) (lifted w)-1) := by
  rw [clipped_mono.map_max,clipped_mono.map_max,clipped_succ,← max_sub_sub_right]
  have hv : 0 ≤ lifted v := Nat.cast_nonneg _
  unfold clipped
  grind

theorem offset_grid (hn : 0 < n) (hv : v.2.1 < v.2.2.2) (w : ℝ) (i : ℤ) :
    offset (gridPoint n w v) (i/w) = gridPoint n w (v.1+i,v.2) := by
  rw [gridPoint,gridPoint,dite_eq_left ⟨hn,hv⟩,dite_eq_left ⟨hn,hv⟩]
  apply Subtype.ext
  simp [offset,embed,add_div]

theorem observe_grid (hn : 0 < n) (hw : 0 < w) (ha : 0 < α)
    (hv : v.2.1 < v.2.2.2) (ρ : Timeline) :
    observe w⁻¹ α⁻¹ (gridPoint n w v) (Intrinsic.field n w α ρ) =
      (clipped (prospectiveScore v.1 v.2.2.1 (ρ (v.2.1,v.2.2.2))) -
        speed*duration v.2.1 v.2.2.2)/α := by
  have h₁ : -w⁻¹ = ((-1:ℤ):ℝ)/w := by simp [neg_div]
  have h₂ : w⁻¹ = ((1:ℤ):ℝ)/w := by simp
  rw [observe,h₁,h₂,offset_grid hn hv,offset_grid hn hv,
    gridPoint_grid hn hw hv,gridPoint_grid hn hw (v := (v.1+(-1),v.2)) hv,
    gridPoint_grid hn hw (v := (v.1+1,v.2)) hv,prospectiveScore,clipped_eq,
    max_div_div_right ha.le,max_sub_sub_right,← one_div α,← sub_div,
    sub_right_comm _ _ 1,max_div_div_right ha.le,max_sub_sub_right]
  simp only [score0,lifted,sub_eq_add_neg]

end Laws

end
end KPZ.Geodesics
