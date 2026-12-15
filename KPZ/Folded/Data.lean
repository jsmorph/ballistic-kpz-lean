module

public import KPZ.Folded.Storage
public meta import KPZ.Folded.GenerateFourteen
public meta import Lean.Elab.Term

namespace KPZ.Folded.Packed

open Lean

private meta def leaf (a : Array ℕ) (bits k : ℕ) : ℕ := Id.run do
  let mut n := 0
  for j in [:256] do
    let i := 256*k+255-j
    if h : i < a.size then n := (n <<< bits) ||| a[i]
  return n

private meta def tree (a : Array ℕ) (bits offset stride : ℕ) : ℕ → Expr
  | 0 => mkApp (mkConst ``Chunks.leaf) (mkRawNatLit (leaf a bits offset))
  | n+1 => mkApp2 (mkConst ``Chunks.node) (tree a bits offset (2*stride) n)
      (tree a bits (offset+stride) (2*stride) n)

scoped elab "fourteenTable" : term => do
  match generate with
  | .error e => throwError "{e}"
  | .ok (rows,arcs) =>
    return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Chunks) (mkConst ``Chunks)
      (tree rows 160 0 1 11) (tree arcs 336 0 1 11)

set_option maxHeartbeats 3000000000 in
@[expose] public noncomputable def data : Data := fourteenTable

end KPZ.Folded.Packed
