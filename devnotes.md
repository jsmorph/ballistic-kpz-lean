# Development journal

## 2026-12-14

The [research draft](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex) has 40 sections and 97 theorem, proposition, lemma, and corollary statements.  The [problem statement](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/problem.md) gives priority to the flat one-point law, including the constant in the fluctuation scale.  The authors describe the proof as provisional.

- [x] Record the draft revision.
- [x] Verify Lean 4.36.0 (aarch64, commit `611c117b`).
- [x] Relate the forward height update to the seed paths of §2.
- [x] Prove the probability bound on decision words.
- [x] Prove stabilization, the duality in law, and integrability of every fixed moment.
- [x] Establish the speed and the law of large numbers for the flat height.
- [x] State Theorem 1.1 with the paper’s Gaussian matrix convention.
- [ ] Prove the fixed-scale deduction and identify the remaining probabilistic estimates.

Section 3 cites two verification programs.  Neither file appears in the source revision.  The text specifies the state update and the integer recursion.

## Clock law

For a duration `t` and a finite set of sites `B`, a particular ordered list of `n` rings has mass `exp (-|B| t) t^n / n!`.  This records the order needed by the height update.  The proof of `restrict_historyLaw` sums over all interleavings with the deleted sites.  [Mathlib’s Kolmogorov extension theorem](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/MeasureTheory/Constructions/KolmogorovExtension.lean) then gives a probability law on compatible lists.  `join_clocks` proves the concatenation identity for independent intervals.  The construction gives the one-time marginals needed for Theorem 1.1.

The exponential weight of a path of maximal depth after a ring at the current site is at most the sum of the three continuation weights times the weight for one decision.  Summing over all histories gives `depthExp_bound`.  Markov’s inequality at exponent one gives `word_bound` with constant `3e`.

## Speed

Independent continuation gives superadditivity of the mean.  Splitting time into blocks of length `s` and a remainder proves convergence to the supremum of the mean rates.  The proof of the law of large numbers uses the expected squared positive part of the deficit from a deterministic level.  Adding a block and increasing that level by the mean score of the block increases this expectation by at most the second moment of the block score.  The normalized error tends to zero by choosing a block with mean rate close to the supremum.

## Sources

The [Armstrong and Bou-Rabee argument for real times](https://github.com/nitromannitol/FPP-variance/blob/95ee324efc21343ba0149ef092418dffaf728ace/IsotropicVariance/Infra/TimeConstant/Fekete.lean) uses integer subadditivity, rounding, and a limit along multiples.  The flat mean is superadditive.  The proof here takes arbitrary real block lengths.

[Armstrong’s landscape code](https://github.com/scottnarmstrong/KPZ-directed-landscape) targets GUE.  Theorem 1.1 uses the GOE edge law with diagonal variance two and off-diagonal variance one.
