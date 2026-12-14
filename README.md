# The flat one-point law for ballistic deposition

This Lean 4.36 project studies [Theorem 1.1 of the research draft](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L69-L98).  The proof of Theorem 1.1 remains open here.  Lean proves a law of large numbers for the flat height on the infinite line.

Each site $i\in\mathbb Z$ has a rate-one Poisson clock.  A ring at $i$ replaces $h_i$ with $\max(h_{i-1}, h_i+1, h_{i+1})$ and leaves the other heights unchanged.  All sites start at zero.  The target is

$$
\frac{h_0(t)-vt}{t^{1/3}}\ \Longrightarrow\ a\,\xi_1
$$

for a fixed $a>0$, with convergence of every fixed moment.  The [one-point statement](KPZ/OnePoint.lean) uses the [GOE edge law](KPZ/GOE.lean) defined by the largest eigenvalue of a real symmetric Gaussian matrix.  The upper-triangular entries are independent, with variance two on the diagonal and one off the diagonal.  Existence of the limiting edge law is part of the target.

## Proofs

| Result | Lean declaration |
| --- | --- |
| A path attaining the variational maximum | [KPZ.variational](KPZ/Deposition.lean) |
| Compatible finite histories on the infinite line | [KPZ.clocks_consistent](KPZ/Clocks.lean) |
| Probability of at least $m$ decisions bounded by $\min(1,\exp(3et-m))$ | [KPZ.word_bound](KPZ/WordBound.lean) |
| Almost-sure stabilization on finite windows | [KPZ.height_stabilizes](KPZ/Height.lean) |
| Equality in law with the seed maximum | [KPZ.duality](KPZ/Height.lean) |
| Integrability of every fixed power at finite times | [KPZ.height_pow_integrable](KPZ/Height.lean) |
| $1\le v=\lim_{t\to\infty}\mathbb E h_0(t)/t\le 3e$ | [KPZ.mean_speed](KPZ/Speed.lean) |
| $h_0(t)/t\to v$ in $L^1$ and in probability | [KPZ.height_speed_L1 and KPZ.height_speed_probability](KPZ/LawOfLargeNumbers.lean) |

The [development journal](devnotes.md) records the proof arguments and open steps.

## Build and axiom check

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```
