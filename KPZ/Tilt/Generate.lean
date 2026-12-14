module

public meta import KPZ.Tilt.Check
public meta import Lean.Elab.Term

namespace KPZ.Tilt.Generate

open Check Lean

meta section

private def encode (f : ℕ → ℕ) : ℕ := Id.run do
  let mut s := 0
  for j in #[0,1,2,4,5,6] do
    s := s ||| (f j <<< (3*j))
  return s

private def generate (steps N : ℕ) : Except String (ℕ × ℕ) := do
  unless N < 8192 do throw "Row numbers must fit in 13 bits"
  let mut states := #[0]
  let mut index : Std.HashMap ℕ ℕ := {(0, 1)}
  let mut rows := #[]
  let mut count := 0
  for k in [:N] do
    unless k < states.size do throw s!"Only {states.size} rows found"
    let mut row := #[]
    for j in [:9] do
      match branch states[k]! j with
      | none => row := row.push 0
      | some f =>
        let t := encode f
        count := count + 1
        match index[t]? with
        | some i => row := row.push i
        | none =>
          states := states.push t
          index := index.insert t states.size
          row := row.push states.size
    rows := rows.push row
  unless states.size = N do throw s!"Found more than {N} rows"
  unless count = 38115 do throw s!"Found {count} surviving transitions"
  let mut v := Array.replicate N 1
  for _ in [:steps] do
    let mut next := #[]
    for row in rows do
      next := next.push (charge fun j => value N (fun k => v[k]!) row[j]!)
    v := next
  let mut data := 0
  let mut weights := 0
  for j in [:N] do
    let k := N-1-j
    unless v[k]! < 2^832 do throw "Weight exceeds 832 bits"
    weights := (weights <<< 832) ||| v[k]!
    let mut line := states[k]!
    for i in [:9] do
      line := line ||| ((rows[k]!)[i]! <<< (21 + 13*i))
    data := (data <<< 138) ||| line
  return (data,weights)

scoped elab "tiltTable" steps:num N:num : term => do
  match generate steps.getNat N.getNat with
  | .error s => throwError "{s}"
  | .ok t => return toExpr t

end

end KPZ.Tilt.Generate
