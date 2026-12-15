# Scott Armstrong’s KPZ and TASEP libraries

[Scott Armstrong, *KPZ-directed-landscape*](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/README.md), revision [9facc8a2301391f391fdee6c0897e3b1c270164c](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c).  Copyright 2026 Scott Armstrong.  The [Apache 2.0 license](LICENSE) comes from that revision.

## Files

The [import list](KPZDirectedLandscape.lean) selects 35 modules in [FieldProbability](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/FieldProbability) and [the field definitions](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/Defs/Field.lean).  The latter module imports ten [definitions](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/Frozen/Defs) of the domain, continuous fields, their laws, and their restrictions, symmetries, independence, and composition.  Paths relative to `KPZDirectedLandscape/` match the sources.  Of 488 upstream modules, 460 match byte for byte.  Each of the 28 changed files begins with a notice.

Armstrong credits [Chris Janjigian’s KPZ project](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f) for the dense evaluation and law extension lemmas, box covers, restriction bounds, and names of the chaining files.  [The upstream credits](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/README.md#credit) describe the relationship.

The [particle proof](../../KPZ/Corner/Particle.lean) imports ten modules from [TASEP](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/TASEP).  The three selected [configuration modules](KPZDirectedLandscape/TASEP/Config) specify particles and jump attempts.  The selected [law modules](KPZDirectedLandscape/TASEP/Law) and four [generator modules](KPZDirectedLandscape/TASEP/Generator) provide the Poisson series and the effect of one more jump attempt.

Another 432 modules supply the [finite-wedge CDF limit](KPZDirectedLandscape/KPZFixedPoint/Representation/FiniteWedgeCdf.lean), [threshold continuity](KPZDirectedLandscape/KPZFixedPoint/Threshold/Continuity.lean), [single-wedge formula](KPZDirectedLandscape/KPZFixedPoint/SingleWedge/OffSite.lean), [Fourier compatibility](KPZDirectedLandscape/Airy/KernelTransform/FourierCompatibility.lean), and their dependencies.  The complete selection comprises 219 TASEP, 139 fixed-point, 39 frozen definitions, 35 field probability, 20 Brownian, 17 Fredholm, 16 Airy, and 3 definition modules.  The [Andréief identity](KPZDirectedLandscape/Fredholm/Andreief/Integral.lean) and the [Brownian existence theorem](KPZDirectedLandscape/Brownian/Wiener/ContinuousLaw.lean) retain Armstrong’s credits to Janjigian for the statements.

## Lean 4.36

The changes in [summation bounds](KPZDirectedLandscape/FieldProbability/Chain/FiniteBound.lean), [moments by scale](KPZDirectedLandscape/FieldProbability/Chain/ScaleMoment.lean), and [compact restrictions](KPZDirectedLandscape/FieldProbability/Exhaustion/Restrictions.lean) update five calls to Mathlib.  The other 43 field modules match the pinned sources.

In the three selected law modules and [attempt rates](KPZDirectedLandscape/TASEP/Generator/Rates.lean), the uniform distribution on labels uses `Measure.uniformOfFinset` on the full finite set.  [The jump recursion](KPZDirectedLandscape/TASEP/Generator/Rates2.lean) exposes `attemptCountMass_succ` for events containing more than one configuration.  Five other particle modules match upstream.

Of the 432 additional modules, 19 need updates to summation, measure theory, strong induction, type inference, or tactics in Lean 4.36.  [Grid cells](KPZDirectedLandscape/Brownian/Grid/Cells.lean) drops trailing whitespace.  The other 412 modules match upstream.

The import list and [axiom audit](Audit.lean) cover the field library.  The [project audit](../../Audit.lean) checks every imported module.  The command `lake env lean vendor/kpz-directed-landscape/Audit.lean` reports the dependencies of all 83 public definitions and theorems after `lake build`.
