module

public import KPZ.Folded.Packed
import Std.Data.HashMap.Basic

namespace KPZ.Folded.Packed

private def count := 511958

private def reflected (x : ℕ) : ℕ := Id.run do
  let mut r := 0
  for j in [:14] do
    r := r * 8 + digit x j
  return r

private def encode (x : ℕ) : ℕ := Id.run do
  let mut a := 0
  for j in [:14] do
    a := a ||| (min (digit x j + 1) 5 <<< (3*j))
  return (x <<< 32) ||| (a <<< 74) ||| (reflected x <<< 116)

/-- For orientation e, rotate the update backwards by e to recover its candidate word.
In the reflected case this becomes a forward rotation of the reversed update.
The five low bits break ties by the least orientation. -/
private def canonical (y : ℕ) : ℕ := Id.run do
  let mut s := y
  let mut r := reflected y
  let mut best := y * 32
  for e in [:14] do
    best := min best (min (s*32 + e) (r*32 + 14 + e))
    s := (s % 2^39) * 8 + (s >>> 39)
    r := (r >>> 3) + ((r % 8) <<< 39)
  return best

private structure Row where
  reward : ℕ
  targets : Vector ℕ 14

private def driftSum (v : Array ℕ) (row : Row) : ℕ :=
  let e := row.targets
  row.reward + v[e[0]]! + v[e[1]]! + v[e[2]]! + v[e[3]]! + v[e[4]]! + v[e[5]]! +
    v[e[6]]! + v[e[7]]! + v[e[8]]! + v[e[9]]! + v[e[10]]! + v[e[11]]! + v[e[12]]! + v[e[13]]!

/-- Breadth-first enumeration and the 274 potential updates for the second row
of Proposition 3.1. The proof checks the resulting drift and all orientations. -/
public def generate : Except String (Array ℕ × Array ℕ) := do
  let first := 5 * ((2^39 - 1) / 7)
  let mut index : Std.HashMap ℕ ℕ := (Std.HashMap.emptyWithCapacity count).insert first 0
  let mut rows := (Array.emptyWithCapacity count).push (encode first)
  let mut edges := Array.emptyWithCapacity count
  let mut graph := Array.emptyWithCapacity count
  for k in [:count] do
    unless k < rows.size do throw s!"Only {rows.size} reachable rows"
    let s := rows[k]!
    let mut reward := 0
    let mut targets := Vector.replicate 14 0
    let mut packed := 0
    for i in [:14] do
      if digit (word s) i == 0 then reward := reward + 1000000
      let c := canonical (advance s i)
      let x := c >>> 5
      let mut t := rows.size
      match index[x]? with
      | some j => t := j
      | none =>
        unless t < count do throw s!"More than {count} reachable rows"
        index := index.insert x t
        rows := rows.push (encode x)
      targets := targets.set! i t
      packed := packed ||| ((28*t + c%32) <<< (24*i))
    graph := graph.push (Row.mk reward targets)
    edges := edges.push packed
  let mut v := Array.replicate count 0
  for _ in [:274] do
    v := graph.map fun row => driftSum v row / 14
  for h : k in [:graph.size] do
    unless v[k]! < 2^32 do throw s!"Potential exceeds 32 bits at row {k}"
    unless 2004877 + 14*v[k]! ≤ driftSum v graph[k] do throw s!"Insufficient drift at row {k}"
    rows := rows.set! k (rows[k]! ||| v[k]!)
  return (rows, edges)

end KPZ.Folded.Packed
