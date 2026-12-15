module

public import KPZ.Offers.Motion

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Diameter

def labels (J : Prizes) (S N : ℝ≥0) (d : ℕ) : Box :=
  J.indices.biUnion fun i => window (J.site i/(d:ℤ)) ⌈2+(N:ℝ)/S⌉₊

variable {J : Prizes} {d : ℕ} {i : ℤ}

theorem labels_card (J : Prizes) (d : ℕ) (hS : 0 < S) (hN : S ≤ N) :
    ((labels J S N d).card:ℝ) ≤ J.indices.card*(9*((N:ℝ)/S)) := by
  have hr : 1 ≤ (N:ℝ)/S := (one_le_div (NNReal.coe_pos.mpr hS)).mpr (NNReal.coe_le_coe.mpr hN)
  apply (Nat.cast_le.mpr Finset.card_biUnion_le).trans
  simp only [window_card,Finset.sum_const,smul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [hr,Nat.ceil_lt_add_one (show 0 ≤ 2+(N:ℝ)/S by positivity)]

theorem label_mem (hS : 0 < S) (hN : S ≤ N) (hD : 0 < D) (hi : i ∈ J.indices)
    (hx : |(x:ℝ)-J.site i| ≤ D*spatialWidth N) :
    x/(span D S:ℤ) ∈ labels J S N (span D S) := by
  let d := span D S
  have hw := spatialWidth_pos hS
  have ha := spatialWidth_pos (hS.trans_le hN)
  have h₁ : spatialWidth N ≤ (N:ℝ)/S*spatialWidth S := by
    have hu := (spatialWidth_ratio hS hN).1
    rw [div_le_div_iff₀ (NNReal.coe_pos.mpr (hS.trans_le hN)) ha] at hu
    rw [div_mul_eq_mul_div,le_div_iff₀ (NNReal.coe_pos.mpr hS)]
    linarith only [hu]
  have hd : 0 < d := Nat.ceil_pos.mpr (mul_pos hD hw)
  let j := J.site i/(d:ℤ)
  have hp : |(J.site i:ℝ)-(j:ℝ)*d| ≤ d := by
    simpa [j] using Ramp.window_iff.mp (mem_window.mpr (place hd (J.site i)))
  have he : |(x:ℝ)-(j:ℝ)*d| ≤ ((N:ℝ)/S+1)*d := by
    have hh : D*spatialWidth N ≤ (N:ℝ)/S*d := by
      apply le_trans (mul_le_mul_of_nonneg_left h₁ hD.le)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    rw [abs_le] at hp hx ⊢
    constructor <;> linarith only [hp,hx,hh]
  have hc : x - j*(d:ℤ) ∈ cell d (x/(d:ℤ)-j) := by
    have hf := mem_cell hd x
    rw [cell,Finset.mem_Ico] at hf ⊢
    rw [sub_mul]
    omega
  have hh := cell_index_bound hd hc (show 0 < (d:ℝ) by positivity) le_rfl
  rw [Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_natCast] at hh
  refine Finset.mem_biUnion.mpr ⟨i,hi,Ramp.window_iff.mpr ?_⟩
  apply hh.trans (le_trans _ (Nat.le_ceil _))
  linarith only [(div_le_iff₀ (show 0 < (d:ℝ) by positivity)).mpr he]

end
end KPZ.Offers
