# Scott Armstrong’s probability library for continuous fields

[Scott Armstrong, *KPZ-directed-landscape*](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/README.md), revision [9facc8a2301391f391fdee6c0897e3b1c270164c](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c).  Copyright 2026 Scott Armstrong.  The [Apache 2.0 license](LICENSE) comes from that revision.

## Files

The [import list](KPZDirectedLandscape.lean) selects 35 modules in [FieldProbability](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/FieldProbability) and [the field definitions](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/Defs/Field.lean).  The latter module imports ten [definitions](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/Frozen/Defs) of the domain, continuous fields, their laws, and their restrictions, symmetries, independence, and composition.  Paths relative to `KPZDirectedLandscape/` match the sources.

Armstrong credits [Chris Janjigian’s KPZ project](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f) for the dense evaluation and law extension lemmas, box covers, restriction bounds, and names of the chaining files.  [The upstream credits](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/README.md#credit) describe the relationship.

## Lean 4.36

The changes in [summation bounds](KPZDirectedLandscape/FieldProbability/Chain/FiniteBound.lean), [moments by scale](KPZDirectedLandscape/FieldProbability/Chain/ScaleMoment.lean), and [compact restrictions](KPZDirectedLandscape/FieldProbability/Exhaustion/Restrictions.lean) update five calls to Mathlib.  The other 43 modules match the pinned sources.

The import list and [axiom audit](Audit.lean) are local.  The command `lake env lean vendor/kpz-directed-landscape/Audit.lean` reports the dependencies of all 83 public definitions and theorems after `lake build`.
