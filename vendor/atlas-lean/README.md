# Couplings from ATLAS

[ATLAS v2](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/README.md), [revision 035e1808ca0c8983682b74153a02628d616d77ce](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/README.md).  Copyright Meta Platforms, Inc. and affiliates.

Meta’s [license file](LICENSE#L1-L5) begins with the following statement before the Apache 2.0 text.

> Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models

[StrassenCoupling](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Probability/StrassenCoupling.lean) proves that inequalities on all upper sets of a finite partially ordered set characterize the existence of an ordered coupling.  The [adaptation](MathlibExt/Probability/StrassenCoupling.lean) updates `Mathlib.Data.Int.Star` to `Mathlib.Algebra.Order.Star.Int` for Lean 4.36.  The proofs match the source.

[Quantiles](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Probability/Quantile.lean) and the [Skorokhod representation theorem](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Probability/SkorokhodRepresentation.lean) match the pinned sources byte for byte.  The latter gives almost sure convergence of coupled passage fields along a weakly convergent sequence in §34.

The [root module](MathlibExt.lean) and [axiom audit](Audit.lean) are local.  After `lake build MathlibExt`, `lake env lean vendor/atlas-lean/Audit.lean` checks ten declarations.
