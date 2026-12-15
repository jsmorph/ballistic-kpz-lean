# Strassen’s theorem for a finite partially ordered set

[ATLAS v2](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/README.md), [revision 035e1808ca0c8983682b74153a02628d616d77ce](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/README.md).  Copyright Meta Platforms, Inc. and affiliates.  The [license](LICENSE) comes from the same revision.

[StrassenCoupling](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Probability/StrassenCoupling.lean) proves that inequalities on all upper sets of a finite partially ordered set characterize the existence of an ordered coupling.  The [adaptation](MathlibExt/Probability/StrassenCoupling.lean) updates `Mathlib.Data.Int.Star` to `Mathlib.Algebra.Order.Star.Int` for Lean 4.36.  The proofs match the source.

The [root module](MathlibExt.lean) and [axiom audit](Audit.lean) are local.  After `lake build MathlibExt`, `lake env lean vendor/atlas-lean/Audit.lean` checks the three public declarations.
