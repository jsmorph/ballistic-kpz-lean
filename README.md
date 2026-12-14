# [KPZ scaling for ballistic deposition](https://github.com/jameshstephens/ballistic-kpz) in Lean 4.36

James Stephens directed the work.  [Theorem 1.1](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L80-L98) predicts $(h_0(t)-vt)/t^{1/3} \Rightarrow a\xi_1$ with $a>0$, GOE Tracy–Widom law, and convergence of all fixed moments.

## Status

[Theorem 1.1](KPZ/OnePoint.lean) remains open.  Each checkmark identifies a result verified in Lean.  The tasks differ in size.

- [x] Construct the [Poisson clock law](KPZ/Clocks.lean) for each interval and prove [independence across disjoint site sets](KPZ/Independence.lean).
- [x] Prove the [path formula](KPZ/Deposition.lean), [stabilization and duality in law](KPZ/Height.lean) (§2).
- [x] Bound [path depth](KPZ/Depth.lean) and prove finiteness of all height moments.
- [x] Prove $h_0(t)/t\to v$ [in probability and in $L^1$](KPZ/LawOfLargeNumbers.lean), with $1\le v\le 3e$.
- [x] Define the [Gaussian matrix edge law](KPZ/GOE.lean) and prove uniqueness of its limit.
- [ ] Prove existence and nondegeneracy of the GOE limit.
- [ ] Bound passage times and prove the quantitative shape estimate (§2).
- [ ] Prove the speed bound, edge gap, and interior differentiability (§§3–5).
- [ ] Construct equilibrium and control deviations from the optimal direction (§§6–16).
- [x] Prove the [pressure limit](KPZ/Pressure.lean) and construct its [inverse scale](KPZ/Inverse.lean) (§17).
- [ ] Compare fluctuation scales and prove tail bounds (§§17–18).
- [ ] Construct limiting passage fields and stationary profiles (§§19–21).
- [ ] Prove the meeting and exchange estimates (§§22–30).
- [ ] Identify the stationary spatial law as Brownian (§§31–32).
- [ ] Derive the GOE limit with moments at the intrinsic scale (§§33–36).
- [ ] Prove regular variation of the height scale with index $1/3$ (§37).
- [ ] Prove the Gaussian response asymptotic and doubling estimate (§§38–39).
- [x] Deduce the [fixed coefficient](KPZ/FixedCoefficient.lean) $a^3=\kappa V_*^2/8$ and transfer the limit and moments assuming the preceding three results, positivity, and monotonicity of the scale.
- [ ] Prove Theorem 1.1 for flat ballistic deposition.

## Build

`lake exe cache get && lake build && lake env lean Audit.lean`
