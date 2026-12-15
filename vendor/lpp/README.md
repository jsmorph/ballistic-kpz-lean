# Finite products of integer counts

[Christopher Janjigian, Firas Rassoul-Agha, and Timo Seppäläinen, *LPP formalizations in Lean*](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/README.md), revision `aed266c9cd28dde9f8b1744603dd37621472c0f7`.  The four source files, [citation](CITATION.cff), and [Apache license](LICENSE) are unchanged.

J. van den Berg and H. Kesten, [*Inequalities with applications to percolation and reliability*](https://doi.org/10.2307/3213860), Journal of Applied Probability **22** (1985), 556–569, Theorem 1.6(ii).  The formalization bounds the probability that a vector of independent integer counts dominates the sum of two witnesses for an increasing event.  Each coordinate law must satisfy $P(X\ge a+b)\le P(X\ge a)P(X\ge b)$.

| Upstream file | Use |
| --- | --- |
| [New better than used laws](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/ProbabilityBasics/Foundations/BK/NBU.lean) | Tail inequality for one integer variable |
| [Identification of coordinates](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/ProbabilityBasics/Foundations/BK/Identification.lean) | Addition of pairs of witnesses |
| [Lemma 1.3](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/ProbabilityBasics/Foundations/BK/Lemma13.lean) | Probability bound for one identification |
| [Theorem 1.6](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/ProbabilityBasics/Foundations/BK/Theorem16.lean) | Probability bound for simultaneous identifications |

The [axiom audit](Audit.lean) covers all 24 public definitions and theorems.  The commands are `lake build ProbabilityBasics.Foundations.BK.Theorem16` and `lake env lean vendor/lpp/Audit.lean`.
