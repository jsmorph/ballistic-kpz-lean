module

public import KPZ.Sharp.Transit.Primary

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}

def ramp (g : Grid) (s : Bool) (i : ℤ) :=
  if s then 10*g.s - (i+1/2 : ℝ)*10/64*g.s else (i+1/2 : ℝ)*10/64*g.s

def level (u : Fin g.rows) (s : Bool) (i : ℤ) : ℤ :=
  u.val + 12800*i + if s then 128000-1000*(2*i+1) else 1000*(2*i+1)

theorem level_aligned (u : Fin g.rows) (s : Bool) (i : ℤ) :
    aligned u i (level u s i) (ramp g s i) := by
  cases s <;> simp only [aligned,Choice.center,level,ramp,Bool.false_eq_true,ite_true,ite_false] <;>
    push_cast <;> rw [g.s_eq] <;> ring

theorem ramp_range (g : Grid) (s : Bool) (hi : 1 ≤ i) (hi' : i ≤ 62) :
    |ramp g s i| ≤ (12-1)*g.s := by
  have h₁ : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h₂ : (i:ℝ) ≤ 62 := by exact_mod_cast hi'
  cases s <;> simp only [ramp,Bool.false_eq_true,ite_true,ite_false,abs_le] <;>
    constructor <;> linarith only [mul_le_mul_of_nonneg_right h₁ g.s_pos.le,
      mul_le_mul_of_nonneg_right h₂ g.s_pos.le,g.s_pos]

theorem ramp_step (g : Grid) (s : Bool) (i : ℤ) :
    ramp g s i-ramp g s (i+1) ≤ 10/64*g.s := by
  cases s <;> simp only [ramp,Bool.false_eq_true,ite_true,ite_false,Int.cast_add,Int.cast_one] <;>
    linarith only [g.s_pos]

theorem ramp_start (u : Fin g.rows) (s : Bool) :
    height u s ≤ Choice.center u+ramp g s 1+15/64*g.s := by
  cases s <;> simp only [height_false,height_true,ramp,Bool.false_eq_true,ite_true,
    ite_false,Int.cast_one] <;> linarith only [g.s_pos]

theorem ramp_end (u : Fin g.rows) (s : Bool) :
    Choice.center u+ramp g s 63 ≤ height u (!s)+5/64*g.s := by
  cases s <;> simp only [Bool.not_true,Bool.not_false,height_false,height_true,ramp,
    Bool.false_eq_true,ite_true,ite_false,Int.cast_ofNat] <;> linarith only [g.s_pos]

theorem level_turns (u : Fin g.rows) (s : Bool) (hi : 1 ≤ i) (hi' : i ≤ 62) :
    0 ≤ turns g i (level u s i) ∧ turns g i (level u s i) ≤ 1 := by
  have hp : (0:ℤ) < g.rows := by exact_mod_cast g.rows_pos
  have hd : (1280000:ℤ) ≤ g.rows := by
    unfold Grid.rows
    have := g.large
    omega
  have h : (u.val:ℤ) < g.rows := by exact_mod_cast u.isLt
  rw [turns,Int.le_ediv_iff_mul_le hp]
  constructor
  · unfold level; split <;> omega
  rw [← Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul hp]
  unfold level
  split <;> omega

theorem level_uses (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (A B : ℝ)
    (hi : 1 ≤ i) (hi' : i ≤ 62) :
    Uses (box c.f 0 407) (positiveEdge g c i (level u s i) A B) := by
  have hb : c.base (tile i (turns g i (level u s i))) ∈ box c.f (c.base 0) 100 := by
    have := level_turns u s hi hi'
    rw [c.base_near,distance_bounds]
    simp only [tile,Prod.fst_zero,Prod.snd_zero,abs_le]
    omega
  rw [c.base_zero] at hb
  intro ω η he
  rw [positiveEdge,positiveEdge,edge_phase g c i _ _ _ ω,edge_phase g c i _ _ _ η]
  congr 1
  refine edge_uses hg _ _ _ _ _ fun p hp => (agree_shift _ _ _ _).mpr (he _ ?_)
  apply box_mono c.drift.le (by decide : 100+200 ≤ 407)
  apply box_add hb
  simpa using (box_shift c.f 0 (c.base (tile i (turns g i (level u s i)))) p 200).mpr hp

end
end KPZ.Sharp.Transit
