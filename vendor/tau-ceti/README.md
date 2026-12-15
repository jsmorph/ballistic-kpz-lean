# TauCeti imports for the GOE edge law

[TauCeti Project, *TauCeti*, version 4.36.0](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0), commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`.  [Apache License 2.0](LICENSE).

The [inventory](SHA256SUMS) covers the 194 unchanged Lean files imported directly or transitively by the [PaperLib modules](../formal-papers/README.md).  Each file retains its upstream path and attribution.

## Credits in the imported files

The links point to TauCeti’s notices.  They distinguish earlier Lean proofs from sources for theorem statements and notation.

| Source credited by TauCeti | Contribution |
| --- | --- |
| Cameron Freer, `graphon` and `exchangeability` | [Measure isomorphisms](TauCeti/MeasureTheory/Measure/Mod0MeasureIso.lean#L20-L23), [distribution functions](TauCeti/Probability/Cdf.lean#L105-L118), [quantiles](TauCeti/Probability/Quantile.lean#L134-L144), [conditional expectation](TauCeti/MeasureTheory/Function/ConditionalExpectation.lean#L49-L53), and [McDiarmid’s inequality](TauCeti/Probability/McDiarmid/Basic.lean#L47-L51) |
| Kitware, including the AIQ DKPS formalization | [Submodule dimension](TauCeti/LinearAlgebra/Dimension/Submodule.lean#L1-L5), [basis spans](TauCeti/Analysis/InnerProductSpace/BasisSpan.lean#L31-L36), [Courant–Fischer](TauCeti/Analysis/InnerProductSpace/CourantFischer.lean#L54-L60), [two reflection identities](TauCeti/Analysis/InnerProductSpace/Reflection.lean#L736-L788), [matrix norms](TauCeti/Analysis/Matrix/EntrywiseOpNorm.lean#L24-L28), [coordinate norms](TauCeti/Analysis/Normed/Lp/PiLp.lean#L45-L50), [exponential decay](TauCeti/Analysis/SpecialFunctions/Pow/Real.lean#L528-L533), [square roots](TauCeti/Analysis/SpecialFunctions/Sqrt.lean#L53-L61), and a [probability bound](TauCeti/MeasureTheory/Measure/Typeclasses/Probability.lean#L36-L41) |
| `human-ai-mathematics/kls-lean` | [Perturbation of an inverse matrix](TauCeti/LinearAlgebra/Matrix/Nonsingular/Inverse.lean#L36-L39) and a [generalization of the determinant derivative](TauCeti/Analysis/Calculus/FDeriv/Det/Basic.lean#L32-L35) |
| Chris Birkbeck and the AINTLIB project | Birkbeck wrote the [triangular matrix module](TauCeti/LinearAlgebra/Matrix/Triangular.lean#L1-L5).  The [integral over a finite union](TauCeti/MeasureTheory/Integral/Bochner/Basic.lean#L191-L196) comes from AINTLIB’s `LeanModularForms`. |
| Michael Stoll, `EllipticCurves` | [Resultant of a polynomial and a linear factor](TauCeti/RingTheory/Polynomial/Resultant/Basic.lean#L67-L72) |
| Harald Husum and Claude Opus 5.5 | [Invariance of the $L^\infty$ seminorm under replacement by an equivalent finite measure](TauCeti/MeasureTheory/Function/Lp/Iterated.lean#L47-L61) |
| Mathlib | Proofs concerning [local integrability](TauCeti/MeasureTheory/Function/LocallyIntegrable.lean#L144-L153), [invariant measures](TauCeti/MeasureTheory/Group/Measure.lean#L168-L197), [beta integrals](TauCeti/Analysis/SpecialFunctions/Beta/Basic.lean#L111-L117), and [moment determinacy](TauCeti/Probability/Moments/Determinacy.lean#L39-L43) |
| Mathlib pull requests | Jeremy Tan’s [square-root proofs](TauCeti/Analysis/SpecialFunctions/Sqrt.lean#L58-L61), Joakim Björnander’s [exponential law statements and memorylessness proof](TauCeti/Probability/Distributions/Exponential/Basic.lean#L76-L78), the [Bessel formula](TauCeti/Analysis/SpecialFunctions/BesselI.lean#L65-L66), [error function statements](TauCeti/Analysis/SpecialFunctions/Erf/Basic.lean#L21-L24), and Kim Morrison’s [analysis of simplification for Hermite polynomials](TauCeti/RingTheory/Polynomial/Hermite/Derivative.lean#L34-L37) |
