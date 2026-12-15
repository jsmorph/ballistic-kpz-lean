# Scott Armstrong’s continuous fields and exclusion process

[Scott Armstrong, *KPZ-directed-landscape*](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/README.md), revision [9facc8a2301391f391fdee6c0897e3b1c270164c](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c).  Copyright 2026 Scott Armstrong.  The [Apache 2.0 license](LICENSE) comes from that revision.

## Files

The [import list](KPZDirectedLandscape.lean) selects 35 modules in [FieldProbability](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/FieldProbability) and [the field definitions](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/Defs/Field.lean).  The latter module imports ten [definitions](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/Frozen/Defs) of the domain, continuous fields, their laws, and their restrictions, symmetries, independence, and composition.  Paths relative to `KPZDirectedLandscape/` match the sources.

Armstrong credits [Chris Janjigian’s KPZ project](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f) for the dense evaluation and law extension lemmas, box covers, restriction bounds, and names of the chaining files.  [The upstream credits](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/README.md#credit) describe the relationship.

The [particle proof](../../KPZ/Corner/Particle.lean) imports ten modules from [TASEP](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/TASEP).  The three [configuration modules](KPZDirectedLandscape/TASEP/Config) specify particles and jump attempts.  The three [law modules](KPZDirectedLandscape/TASEP/Law) and four [generator modules](KPZDirectedLandscape/TASEP/Generator) provide the Poisson series and the effect of one more jump attempt.

## Lean 4.36

The changes in [summation bounds](KPZDirectedLandscape/FieldProbability/Chain/FiniteBound.lean), [moments by scale](KPZDirectedLandscape/FieldProbability/Chain/ScaleMoment.lean), and [compact restrictions](KPZDirectedLandscape/FieldProbability/Exhaustion/Restrictions.lean) update five calls to Mathlib.  The other 43 field modules match the pinned sources.

In the three law modules and [attempt rates](KPZDirectedLandscape/TASEP/Generator/Rates.lean), the uniform distribution on labels uses `Measure.uniformOfFinset` on the full finite set.  [The jump recursion](KPZDirectedLandscape/TASEP/Generator/Rates2.lean) exposes `attemptCountMass_succ` for events containing more than one configuration.  Five other particle modules match upstream.

The import list and [axiom audit](Audit.lean) cover the field library.  The [project audit](../../Audit.lean) also checks the particle modules.  The command `lake env lean vendor/kpz-directed-landscape/Audit.lean` reports the dependencies of all 83 public definitions and theorems after `lake build`.
