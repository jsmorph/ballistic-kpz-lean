# [KPZ scaling for ballistic deposition](https://github.com/jameshstephens/ballistic-kpz) in Lean 4.36

James Stephens directed the work.  [Theorem 1.1](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L80-L98) predicts $(h_0(t)-vt)/t^{1/3} \Rightarrow a\xi_1$ with $a>0$, GOE Tracy–Widom law, and convergence of all fixed moments.

## Status

Lean [proves](KPZ/LawOfLargeNumbers.lean) $h_0(t)/t \to v$ in $L^1$ and in probability, with $1\le v\le 3e$.  The [fixed coefficient](KPZ/FixedCoefficient.lean) follows from the intrinsic limit and response estimates.  These inputs and [Theorem 1.1](KPZ/OnePoint.lean) remain open.

## Build

`lake exe cache get && lake build && lake env lean Audit.lean`
