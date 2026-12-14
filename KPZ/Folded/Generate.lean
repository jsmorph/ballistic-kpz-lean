module

public meta import KPZ.Folded.Check
public meta import Lean.Elab.Term

namespace KPZ.Folded.Generate

open Check Lean

meta section

private def encode (W : ℕ) (d : ℕ → ℕ) : ℕ := Id.run do
  let mut s := 0
  for j in [:W] do
    s := s ||| (d j <<< (32 + 3*j))
  return s

private def register (W s k : ℕ) (index : Std.HashMap ℕ ℕ) : Std.HashMap ℕ ℕ := Id.run do
  let mut result := index
  for r in [:2*W] do
    let t := encode W fun j => gap s (transform W r j)
    result := result.insert t (2*W*k+r)
  return result

private def generate (W D Q steps N : ℕ) : Except String (ℕ × ℕ) := do
  let first := encode W fun j => if j = 0 then 0 else D+1
  let mut index := register W first 0 {}
  let mut states := #[first]
  let mut transitions := #[]
  let mut rewards := #[]
  for k in [:N] do
    unless k < states.size do throw s!"Only {states.size} rows found"
    let s := states[k]!
    rewards := rewards.push (Q * total (inc s) W)
    let mut row := #[]
    for i in [:W] do
      let t := encode W (change W D s i)
      match index[t]? with
      | some e => row := row.push e
      | none =>
        row := row.push (2*W*states.size)
        index := register W t states.size index
        states := states.push t
    transitions := transitions.push row
  unless states.size = N do throw s!"Found more than {N} rows"
  let mut v := Array.replicate N 0
  for _ in [:steps] do
    let mut next := #[]
    for k in [:N] do
      let mut z := rewards[k]!
      for e in transitions[k]! do
        z := z + v[e/(2*W)]!
      next := next.push (z/W)
    v := next
  let mut table := 0
  let mut edges := 0
  for j in [:N] do
    let k := N-1-j
    unless v[k]! < 2^32 do throw "Potential exceeds 32 bits"
    table := (table <<< (32+3*W)) ||| states[k]! ||| v[k]!
    for i in [:W] do
      let e := (transitions[k]!)[W-1-i]!
      unless e < 2^32 do throw "Edge exceeds 32 bits"
      edges := (edges <<< 32) ||| e
  return (table,edges)

scoped elab "foldedTable" W:num D:num Q:num n:num N:num : term => do
  match generate W.getNat D.getNat Q.getNat n.getNat N.getNat with
  | .error s => throwError "{s}"
  | .ok t => return toExpr t

end

end KPZ.Folded.Generate
