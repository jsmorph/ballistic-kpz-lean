module

public import KPZ.Sharp.Edge

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower

variable {c : Setup} {g : Grid} {i j h k : ℤ} {ω : Inputs} {a b v : Vertex}
  {q A B : ℝ} {p : List Vertex}

def row (g : Grid) (i j : ℤ) : ℤ := 12800*i + g.rows*j

theorem row_neg (g : Grid) (i j : ℤ) : row g (-i) (-j) = -row g i j := by
  rw [row,row]; ring

theorem row_mul (g : Grid) (i j : ℤ) : (row g i j:ℝ)*g.σ = g.s*i+j := by
  rw [row]
  push_cast
  rw [g.s_eq]
  linarith only [congrArg (fun x : ℝ => x*j) g.σ_mul]

theorem band_shift (g : Grid) (c : Setup) (j h k : ℤ) (v : Vertex) :
    band g c (k+row g j h) (v.shift (c.base (tile j h))) ↔ band g c k v := by
  rw [band,band,shift_ordinate,Int.cast_add,add_mul,row_mul]
  ring_nf

theorem Link.shift (hl : Link g c i k (Road.shift (c.base (tile j h)) ω) a b q p) :
    Link g c (i+j) (k+row g j h) ω (a.shift (c.base (tile j h))) (b.shift (c.base (tile j h)))
      q (p.map fun u => u.shift (c.base (tile j h))) := by
  rw [Link,show i+j+1 = i+1+j by omega,on_shift,on_shift,label_shift,label_shift]
  refine ⟨hl.1,hl.2.1,hl.2.2.1.shift,?_⟩
  change ∀ u ∈ (a::p).map (fun v => v.shift (c.base (tile j h))), band g c (k+row g j h) u
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  exact (band_shift _ _ _ _ _ _).mpr (hl.2.2.2 _ hv)

theorem edge_shift_le (g : Grid) (c : Setup) (i j h k : ℤ) (A B : ℝ) (ω : Inputs) :
    edge g c (i+j) (k+row g j h) A B ω ≤
      edge g c i k A B (Road.shift (c.base (tile j h)) ω) := by
  apply le_csInf (offers_nonempty _ _ _ _ _ _ _)
  rintro x (rfl|⟨a,b,q,p,hl,rfl⟩)
  · exact edge_le _ _ _ _ _ _ _
  exact hl.shift.le A B

theorem edge_shift (g : Grid) (c : Setup) (i j h k : ℤ) (A B : ℝ) (ω : Inputs) :
    edge g c (i+j) (k+row g j h) A B ω =
      edge g c i k A B (Road.shift (c.base (tile j h)) ω) := by
  refine le_antisymm (edge_shift_le _ _ _ _ _ _ _ _ _) ?_
  simpa only [row_neg,← tile_neg,add_neg_cancel_right,Road.shift_shift,← c.base_add,
    neg_add_cancel,c.base_zero,Road.shift_zero] using
    edge_shift_le g c (i+j) (-j) (-h) (k+row g j h) A B (Road.shift (c.base (tile j h)) ω)

def phase (g : Grid) (i k : ℤ) : Fin g.rows :=
  ⟨((k-12800*i) % g.rows).toNat, by
    have := Int.emod_lt_of_pos (k-12800*i) (show 0 < (g.rows:ℤ) by exact_mod_cast g.rows_pos)
    have := g.rows_pos
    omega⟩

def turns (g : Grid) (i k : ℤ) := (k-12800*i)/(g.rows:ℤ)

theorem phase_val (g : Grid) (i k : ℤ) :
    ((phase g i k).val : ℤ) = (k-12800*i) % g.rows :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (show 0 < (g.rows:ℤ) by exact_mod_cast g.rows_pos).ne')

theorem phase_add (g : Grid) (i k : ℤ) (a : Fin g.rows) :
    phase g i (k+a) = a + phase g i k := by
  apply Fin.ext
  rw [← Int.ofNat_inj,phase_val,Fin.val_add,Int.natCast_emod,Int.natCast_add,phase_val,
    show k+↑a.val-12800*i = ↑a.val+(k-12800*i) by omega,Int.add_emod]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg a.val) (Int.ofNat_lt.mpr a.isLt)]

theorem unravel (g : Grid) (i k : ℤ) :
    ((phase g i k).val:ℤ) + row g i (turns g i k) = k := by
  rw [phase_val,turns,row]
  linarith only [Int.emod_add_mul_ediv (k-12800*i) g.rows]

theorem edge_phase (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) (ω : Inputs) :
    edge g c i k A B ω = edge g c 0 (phase g i k) A B
      (Road.shift (c.base (tile i (turns g i k))) ω) := by
  simpa only [zero_add,unravel] using
    edge_shift g c 0 i (turns g i k) (phase g i k) A B ω

end
end KPZ.Sharp
