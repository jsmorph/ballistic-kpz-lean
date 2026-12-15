module

public import KPZ.Folded.Packed

@[expose] public section

namespace KPZ.Folded.Packed

open FiniteCheck

inductive Chunks where
  | leaf (n : ℕ)
  | node (l r : Chunks)

def Chunks.get : Chunks → ℕ → ℕ
  | .leaf n, _ => n
  | .node l r, i => if Nat.beq (i%2) 0 then l.get (i/2) else r.get (i/2)

abbrev Data := Chunks × Chunks

def table (d : Data) (k : ℕ) := (d.1.get (k/256) >>> ((k%256)*160)) % 2^160

def edges (d : Data) (k i : ℕ) :=
  let e := d.2.get (k/256) >>> ((k%256)*336)
  (e >>> (i*24)) % 2^24

def first (s : ℕ) :=
  every (fun j => Nat.beq (digit (oriented s 13) j) (if Nat.beq j 0 then 0 else 5)) 14

def Batch (d : Data) (b : ℕ) : Prop :=
  ∀ j : Fin 125, block (row (table d) (edges d)) 511958 256 (125*b+j.val) = true

theorem all_rows {d : Data} (h : ∀ b : Fin 16, Batch d b) :
    ∀ k, k < 511958 → row (table d) (edges d) k = true := by
  apply blocks (B := 256) (M := 2000) (by decide) (by decide)
  intro j
  have hj := j.isLt
  have hb := h ⟨j.val/125,by omega⟩ ⟨j.val%125,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.div_add_mod] using hb

end KPZ.Folded.Packed
