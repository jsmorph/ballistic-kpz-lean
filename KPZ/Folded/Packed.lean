module

public import KPZ.Folded.Check

@[expose] public section

namespace KPZ.Folded.Packed

open FiniteCheck Check

/-- A row contains a 32-bit potential, the 14 gaps, the gaps raised by one with
saturation, and the gaps in reverse order.  A gap occupies three bits. -/
def value (s : ℕ) := s % 2^32
def word (s : ℕ) := (s >>> 32) % 2^42
def raised (s : ℕ) := (s >>> 74) % 2^42
def mirror (s : ℕ) := (s >>> 116) % 2^42
def digit (s j : ℕ) := (s >>> (3*j)) % 8
def state (s : ℕ) : State 14 := fun j => digit (word s) j

def valid (s : ℕ) : Bool :=
  every (fun j =>
    let b := digit (word s) j
    Nat.ble b 5 && Nat.beq (digit (raised s) j) (min (b+1) 5) &&
      Nat.beq (digit (mirror s) (13-j)) b) 14

def rotate (s r : ℕ) := ((s*(2^42+1)) >>> (3*r)) % 2^42

/-- The ringing site and its neighbors occupy digits 1, 0, and 2 after rotation. -/
def advance (s i : ℕ) :=
  let r := (i+13)%14
  let y := rotate (word s) r
  let a := (y >>> 3) % 8
  if Nat.blt 4 a then y
  else if Nat.beq a 0 then (rotate (raised s) r >>> 9)*512 + 65
  else (y >>> 9)*512 + min (y % 8) a + (a-1)*8 + min ((y >>> 6) % 8) a *64

def oriented (t e : ℕ) :=
  rotate (if Nat.blt (e%28) 14 then word t else mirror t) (e%14)

def dest (e : ℕ) := (e/28) % 511958

def row (table : ℕ → ℕ) (edges : ℕ → ℕ → ℕ) (k : ℕ) : Bool :=
  let s := table k
  let t := fun i => table (dest (edges k i))
  valid s &&
  Nat.ble (2004877 + 14*value s)
    (1000000*total (fun j => if Nat.beq (digit (word s) j) 0 then 1 else 0) 14
      + total (fun i => value (t i)) 14) &&
  every (fun i => Nat.beq (advance s i) (oriented (t i) (edges k i))) 14

end KPZ.Folded.Packed
