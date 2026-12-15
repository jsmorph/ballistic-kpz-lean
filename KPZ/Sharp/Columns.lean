module

public import KPZ.Sharp.Walls

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower

def left (g : Grid) (H : ℕ) (x : Point) : ℤ :=
  ⌊(x.1*H-x.2*g.σ)/(1-g.s)⌋-10

def right (g : Grid) (H : ℕ) (x : Point) : ℤ :=
  ⌊(((x.1:ℝ)+1)*H-x.2*g.σ)/(1-g.s)⌋+10

def columns (g : Grid) (H : ℕ) (x : Point) := Finset.Ico (left g H x) (right g H x)

variable {g : Grid} {H : ℕ} {x : Point} {i j k : ℤ}

theorem left_time (g : Grid) (H : ℕ) (x : Point) :
    x.1*(H:ℝ)-11 ≤ levelTime g (left g H x) x.2 ∧
    levelTime g (left g H x) x.2 ≤ x.1*(H:ℝ)-8 := by
  let a := (x.1*(H:ℝ)-x.2*g.σ)/(1-g.s)
  have ha := (le_div_iff₀ g.remaining).mp (Int.floor_le a)
  have hb := (div_lt_iff₀ g.remaining).mp (Int.lt_floor_add_one a)
  rw [levelTime,left,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [ha,hb,g.s_le,g.s_pos]

theorem right_time (g : Grid) (H : ℕ) (x : Point) :
    ((x.1:ℝ)+1)*H+8 ≤ levelTime g (right g H x) x.2 ∧
    levelTime g (right g H x) x.2 ≤ ((x.1:ℝ)+1)*H+10 := by
  let a := (((x.1:ℝ)+1)*H-x.2*g.σ)/(1-g.s)
  have ha := (le_div_iff₀ g.remaining).mp (Int.floor_le a)
  have hb := (div_lt_iff₀ g.remaining).mp (Int.lt_floor_add_one a)
  rw [levelTime,right,Int.cast_add,Int.cast_ofNat]
  constructor <;> linarith only [ha,hb,g.s_le,g.s_pos]

theorem levelTime_mono (g : Grid) (k : ℤ) :
    levelTime g i k ≤ levelTime g j k ↔ i ≤ j := by
  rw [levelTime,levelTime,add_le_add_iff_right,mul_le_mul_iff_right₀ g.remaining,
    Int.cast_le]

theorem columns_time (hi : i ∈ columns g H x) :
    x.1*(H:ℝ)-11 ≤ levelTime g i x.2 ∧ levelTime g i x.2 ≤ ((x.1:ℝ)+1)*H+10 :=
  ⟨(left_time _ _ _).1.trans ((levelTime_mono g _).mpr (Finset.mem_Ico.mp hi).1),
    ((levelTime_mono g _).mpr (Finset.mem_Ico.mp hi).2.le).trans (right_time _ _ _).2⟩

theorem columns_size (g : Grid) (hH : 40 ≤ H) (x : Point) :
    (H:ℝ) ≤ (columns g H x).card ∧ ((columns g H x).card:ℝ) ≤ 3*H := by
  have hH' : (40:ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨ha,hb⟩ := left_time g H x
  obtain ⟨hc,hd⟩ := right_time g H x
  have he : left g H x ≤ right g H x := (levelTime_mono g x.2).mp
    (by linarith only [hb,hc,hH'])
  have hf : ((columns g H x).card:ℝ) = (right g H x:ℝ) - left g H x := by
    rw [columns,Int.card_Ico,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr he),
      Int.cast_sub]
  unfold levelTime at ha hb hc hd
  rw [hf]
  constructor <;> apply le_of_mul_le_mul_left _ g.remaining <;>
    linarith only [ha,hb,hc,hd,hH',mul_le_mul_of_nonneg_right g.s_le (Nat.cast_nonneg H),
      mul_pos g.s_pos (show (0:ℝ) < H by linarith only [hH'])]

end
end KPZ.Sharp
