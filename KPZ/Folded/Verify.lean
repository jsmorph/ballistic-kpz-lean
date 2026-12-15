module

public import KPZ.Folded.Advance
public import KPZ.Folded.Storage

@[expose] public section

namespace KPZ.Folded.Packed

open Check FiniteCheck

private theorem first_equivalent {s : ℕ} (h : first s = true) (hv : valid s = true) :
    Equivalent (initial 14 4) (state s) := by
  have he : initial 14 4 = fun j : Fin 14 => digit (oriented s 13) j := by
    funext j
    have hj := of_every h j j.isLt
    simp only [Nat.beq_eq] at hj
    simpa only [initial,Fin.ext_iff,Fin.val_zero] using hj.symm
  rw [he]
  exact oriented_correct hv 13

theorem checked {d : Data} (h₀ : first (table d 0) = true)
    (h : ∀ b : Fin 16, Batch d b) :
    Nonempty (Drift 14 4 1000000 2004877) := by
  let next (k : Fin 511958) (i : Fin 14) : Fin 511958 :=
    ⟨dest (edges d k i),Nat.mod_lt _ (by decide)⟩
  have hr (k : Fin 511958) := all_rows h k k.isLt
  have hv (k : Fin 511958) : valid (table d k) = true := by
    have hk := hr k
    simp only [row,Bool.and_eq_true] at hk
    exact hk.1.1
  refine drift_of_table (fun k => state (table d k)) (fun k => value (table d k))
    next ⟨0,first_equivalent h₀ (hv 0)⟩ ?_ ?_
  · intro k i
    have hk := hr k
    simp only [row,Bool.and_eq_true] at hk
    have he := Nat.beq_eq.mp (of_every hk.2 i i.isLt)
    have ha := advance_correct (hv k) i
    rw [he] at ha
    exact ha.trans (oriented_correct (hv (next k i)) (edges d k i))
  intro k
  have hk := hr k
  simp only [row,Bool.and_eq_true,Nat.ble_eq,total_eq_sum,Nat.beq_eq] at hk
  exact hk.1.2

end KPZ.Folded.Packed
