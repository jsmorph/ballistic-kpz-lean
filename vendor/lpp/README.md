# Disjoint occurrence and exponential last-passage percolation

[Christopher Janjigian, Firas Rassoul-Agha, and Timo Seppäläinen, *LPP formalizations in Lean*](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/README.md), revision `aed266c9cd28dde9f8b1744603dd37621472c0f7`.  Six source files, the [citation](CITATION.cff), and [Apache license](LICENSE) are unchanged.

## Disjoint occurrence

J. van den Berg and H. Kesten, [*Inequalities with applications to percolation and reliability*](https://doi.org/10.2307/3213860), Journal of Applied Probability **22** (1985), 556–569, Theorem 1.6(ii).  The formalization bounds the probability that a vector of independent integer counts dominates the sum of two witnesses for an increasing event.  Each coordinate law must satisfy $P(X\ge a+b)\le P(X\ge a)P(X\ge b)$.

| Upstream file | Use |
| --- | --- |
| [New better than used laws](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/ProbabilityBasics/Foundations/BK/NBU.lean) | Tail inequality for one integer variable |
| [Identification of coordinates](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/ProbabilityBasics/Foundations/BK/Identification.lean) | Addition of pairs of witnesses |
| [Lemma 1.3](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/ProbabilityBasics/Foundations/BK/Lemma13.lean) | Probability bound for one identification |
| [Theorem 1.6](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/ProbabilityBasics/Foundations/BK/Theorem16.lean) | Probability bound for simultaneous identifications |

## Exponential layers

The [Burke map](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/Martin2004/Probability/BurkeCell.lean) takes independent exponentials of rates $1-ρ$, $ρ$, and $1$ to a new triple with the same law.  The [density calculation](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/Martin2004/Probability/BurkeDensity.lean) and the cell proof are unchanged.  The upstream [exponential-law file](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/Martin2004/Probability/ExponentialLaw.lean) proves the scaling identity, tail probability, and moments.  The local version removes the lattice environment import and the two shape and environment results.  It makes the integer moment calculation public.

The three modules support the [layer identity](../../KPZ/Reference/Rows.lean) in §34.  The upstream project uses this argument for the exponential shape in [James Martin, *Limiting shape for directed percolation models*](https://doi.org/10.1214/009117904000000838).

## Verification

The [axiom audit](Audit.lean) covers all 40 public declarations.  The commands are `lake build ProbabilityBasics.Foundations.BK.Theorem16 Martin2004.Probability.BurkeCell` and `lake env lean vendor/lpp/Audit.lean`.
