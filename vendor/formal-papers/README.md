# GOE edge limit from PaperLib

The Formal Papers Authors, [*Formal Papers: A Shared Lean 4 Library and Formalized Paper Corpus*](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) (2026), commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`.  [Apache License 2.0](LICENSE).  The [upstream citation](CITATION.cff) and [references by module](References.md) accompany the code.

The [inventory](SHA256SUMS) covers 26 unchanged source files.  They comprise the [GOE edge law](PaperLib/Probability/RandomMatrixUniversality/GOEEdgeLimit.lean) and all its PaperLib imports.  The remaining imports come from [TauCeti](../tau-ceti/README.md) and Mathlib v4.36.0.  The theorem `ProbabilityTheory.goe_tracy_widom_edge_law_zfc` gives convergence at every real threshold, in all dimensions, to the Airy Hankel determinant.
