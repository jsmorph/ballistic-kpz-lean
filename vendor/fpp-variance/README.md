# The modified Poincaré inequality

Scott Armstrong and Ahmed Bou-Rabee, [*FPPVariance*](https://github.com/nitromannitol/FPP-variance/blob/95ee324efc21343ba0149ef092418dffaf728ace/README.md), [revision 95ee324efc21343ba0149ef092418dffaf728ace](https://github.com/nitromannitol/FPP-variance/blob/95ee324efc21343ba0149ef092418dffaf728ace/CITATION.cff).  Copyright 2026 Scott Armstrong and Ahmed Bou-Rabee.  The [Apache 2.0 license](LICENSE) and [citation record](CITATION.cff) match that revision.

The authors formalized [*Curvature and variance in lattice first-passage percolation*](https://github.com/nitromannitol/FPP-variance/blob/95ee324efc21343ba0149ef092418dffaf728ace/papers/CurvatureVariance.pdf) and [*Fluctuation bounds for rotationally invariant first-passage percolation*](https://github.com/nitromannitol/FPP-variance/blob/95ee324efc21343ba0149ef092418dffaf728ace/papers/IsotropicVariance.pdf).  The [finite-alphabet bound](CurvatureVariance/Infra/Entropy/ModifiedPoincareAtoms.lean) is the form of [Benaïm and Rossignol, Proposition 2.1](https://arxiv.org/abs/math/0609730v2) used in §17 of the ballistic deposition draft.

Armstrong and Bou-Rabee credit `Critical2DKPZ` at `f1c98da` and `subdiffusive-process` at `4c6b8fa` for their [coordinate conditioning and resampling code](CurvatureVariance/Infra/EfronStein/Coordinates.lean#L1-L10).  Their [proof that splicing preserves measure](CurvatureVariance/Infra/Entropy/Splice.lean#L6-L8) adapts a proof by Ahmed Bou-Rabee and the formal-math contributors in `Critical2DKPZ`.

## Files and changes

The imports in the [axiom audit](Audit.lean) list all 16 upstream modules.  Paths under `CurvatureVariance/` match the [upstream paths](https://github.com/nitromannitol/FPP-variance/tree/95ee324efc21343ba0149ef092418dffaf728ace/CurvatureVariance).  The port replaces six deprecated Mathlib calls in [tensorization](CurvatureVariance/Infra/Entropy/Tensorization.lean) and [the general inequality](CurvatureVariance/Infra/Entropy/ModifiedPoincare.lean).  It uses the global names `tsum_add`, `tsum_le_tsum`, and `tsum_comm`.  The other 14 files are unchanged.

The [root module](CurvatureVariance.lean) and audit are local.  After `lake build`, `lake env lean vendor/fpp-variance/Audit.lean` checks the axioms of 168 declarations.
