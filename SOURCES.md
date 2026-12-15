# Sources for Theorem 1.1

The [research draft](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex) and [problem statement](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/problem.md) specify the model, estimates, and target.  [James Stephens](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/README.md#authorship-and-review) directed the work and attributes the draft to 6.3 Astra.  The source revision is `664382426b3d587ce6ba779cafcf1d474cdbab50`.  Section and result numbers refer to that revision.

## Adapted Lean code

[Le Chen, *rmt-foundations*, version 0.2.0](https://doi.org/10.5281/zenodo.23539485), [revision 11ad927a](https://github.com/chenle02/rmt-foundations-lean/blob/11ad927a9ff0bc7eee8648333dd8e81769603cd0/CITATION.cff), Apache-2.0.  The [file register](vendor/rmt-foundations/README.md) identifies all 22 modules and the changes for Lean 4.36.  The [logarithmic right-tail proof](KPZ/GOE/Tail.lean) uses [the sharp order-one tail](https://github.com/chenle02/rmt-foundations-lean/blob/11ad927a9ff0bc7eee8648333dd8e81769603cd0/RMTFoundations/TracyWidom/TW1SharpRightTail.lean) for the Fredholm determinant.  The [integrability proof](KPZ/GOE/Moments.lean) uses Chen’s [left-tail trace estimates](https://github.com/chenle02/rmt-foundations-lean/blob/11ad927a9ff0bc7eee8648333dd8e81769603cd0/RMTFoundations/TracyWidom/LeftTail.lean).  Identifying this distribution with the [Gaussian matrix edge limit](KPZ/GOE.lean) remains open.

Chen’s [attribution notice](vendor/rmt-foundations/NOTICE) credits Adam Benenson’s `compact-spectral` at `72cd62dbdd4c397d26fc0c5777d60fea2211e938` for spectral results in `Airy/Spectral.lean` and `TracyWidom/LeftTail.lean`, and Moritz Doll and Mathlib contributors for regularized hypergeometric functions in `Airy/Core.lean`.  All three files retain their source notices.  The Tau Ceti attribution concerns a GUE Hermite module outside this selection.

[Scott Armstrong, *KPZ-directed-landscape*](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c), revision `9facc8a2301391f391fdee6c0897e3b1c270164c`, Apache-2.0.  The [module register and attribution](vendor/kpz-directed-landscape/README.md) cover the 35 probability modules, 11 modules defining continuous fields and their laws, and the three files changed for Mathlib 4.36.  The [passage field](KPZ/Intrinsic/Field.lean) uses Armstrong’s domain with coordinate order (x,s,y,t).  The [Hölder estimate](KPZ/Intrinsic/Holder.lean) follows the compact restriction argument in `FieldProbability.Tightness.Window`.  The tightness and moment proofs use `Tightness.Local`, `Holder.Moment`, `Boxes.Cover`, and `Weak.Sequence`.  The [profile compactness proof](KPZ/Profiles/Ascoli.lean) adapts the closed embedding in [Armstrong’s proof of compactness for Hölder sets](vendor/kpz-directed-landscape/KPZDirectedLandscape/FieldProbability/Ascoli/HolderSets.lean).  The [profile tightness proof](KPZ/Profiles/Tightness.lean) also uses `Tightness.Local`.  Armstrong credits [Chris Janjigian’s KPZ project at 83ea996](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f) for several results and proof methods.

[Scott Armstrong and Ahmed Bou-Rabee, *FPPVariance*](https://github.com/nitromannitol/FPP-variance/blob/95ee324efc21343ba0149ef092418dffaf728ace/README.md), revision `95ee324efc21343ba0149ef092418dffaf728ace`, Apache-2.0.  Their [finite-alphabet theorem](https://github.com/nitromannitol/FPP-variance/blob/95ee324efc21343ba0149ef092418dffaf728ace/CurvatureVariance/Infra/Entropy/ModifiedPoincareAtoms.lean) specializes [Benaïm and Rossignol, Proposition 2.1](https://arxiv.org/abs/math/0609730v2).  The [file register](vendor/fpp-variance/README.md) identifies the 16 modules, the authors’ papers, and the changes for Lean 4.36.  The [variance bound](KPZ/Gain/Poincare.lean) also uses their decomposition into martingale increments to handle zero influence.

[Meta Platforms and affiliates, *ATLAS*, version 2](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/README.md), revision `035e1808ca0c8983682b74153a02628d616d77ce`, Apache-2.0.  The [file register](vendor/atlas-lean/README.md) identifies the adaptation of [Strassen’s theorem for finite partially ordered sets](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Probability/StrassenCoupling.lean).  The coupling argument in §§27 and 30 requires the special case of finitely many indicators.

[Christopher Janjigian, Firas Rassoul-Agha, and Timo Seppäläinen, *LPP formalizations in Lean*](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/CITATION.cff), revision `aed266c9cd28dde9f8b1744603dd37621472c0f7`, Apache-2.0.  Four [unchanged modules](vendor/lpp/README.md) prove the finite-product inequality for integer counts used in the disjoint occurrence argument of §27.  The source is J. van den Berg and H. Kesten, [*Inequalities with applications to percolation and reliability*](https://doi.org/10.2307/3213860), Theorem 1.6(ii).

For §34, the same project supplies [the Burke identity for one cell](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/Martin2004/Probability/BurkeCell.lean), [its density calculation](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/Martin2004/Probability/BurkeDensity.lean), and [moments of exponential variables](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/Martin2004/Probability/ExponentialLaw.lean).  The [module register](vendor/lpp/README.md#exponential-layers) lists the changes.  The [law of the exponential rows](KPZ/Reference/Rows.lean) and [reversal over all layers](KPZ/Reference/Adjoint.lean) use the resulting independent pair of exponential weights and the difference of the original pair.

## Mathematical arguments

| Source | Use in this project |
| --- | --- |
| Jnaneshwar Baslingker, Daniel Spivak, and Bálint Virág, [*Sharp integral condition for linear growth of greedy lattice animals*](https://arxiv.org/abs/2611.24341v1), Theorem 2 | Comparison in §§9 and 13.  The [Lean proof for bounded independent weights](KPZ/Comparison/Independent.lean) uses sums over lattice routes. |
| The same authors, [*The shape function of last passage percolation up to constants*](https://arxiv.org/abs/2611.24319v1) | Lower bound for increasing chains in the comparison.  The [proof notes](devnotes.md#comparison-with-increasing-chains) describe the insertion argument and changes of scale. |

## Sources for the reference limit

| Source | Scope |
| --- | --- |
| Elia Bisi and Nikos Zygouras, [*GOE and Airy₂→₁ marginal distribution via symplectic Schur functions*](https://arxiv.org/abs/1711.05120v2), Theorem 1.1 | Point-to-line passage with $2m$ vertices.  Setting $γ=1/2$ gives centering $4m$ and scale $(4m)^{1/3}$.  The limit theorem remains open in Lean. |
| Bisi and Zygouras, [*Point-to-line polymers and orthogonal Whittaker functions*](https://arxiv.org/abs/1703.07337v5) | Finite point-to-line distribution used in the preceding paper. |
| Elnur Emrah, Christopher Janjigian, and Timo Seppäläinen, [*Right-tail moderate deviations in the exponential last-passage percolation*](https://arxiv.org/abs/2004.04285), Proposition 2.1 | The authors change the boundary rates to prove Rains’s identity.  The [proof in Lean](KPZ/Reference/Rains.lean) changes the increment law on one half of the antidiagonal.  It uses [independence of column increments](KPZ/Reference/Column.lean) and [a finite product of density ratios](KPZ/Reference/TiltRows.lean). |
| The same authors, [*Optimal-order exit point bounds in exponential last-passage percolation via the coupling technique*](https://arxiv.org/abs/2105.09402) | Estimates on transversal exits relevant to the separated windows in §34. |
| Elnur Emrah, Nicos Georgiou, and Janosch Ortmann, [*Coupling derivation of optimal-order central moment bounds in exponential last-passage percolation*](https://arxiv.org/abs/2204.06613v2) | Bounds on the negative part of the centered point-to-point height. |
| Craig A. Tracy and Harold Widom, [*Matrix kernels for the Gaussian orthogonal and symplectic ensembles*](https://doi.org/10.5802/aif.2158) | Candidate approach to the GOE matrix edge limit. |

## Compiler and libraries

The [Lean 4.36.0 compiler](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) checks the proofs.  The [Lake manifest](lake-manifest.json) pins Mathlib v4.36.0 and its dependencies.  Each link points to the license at the pinned revision.

| Package | Revision | License |
| --- | --- | --- |
| mathlib | `fc4f59e577fe` | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE) |
| plausible | `054b228ce0ac` | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/054b228ce0ac61d767c6e71ba73a24728f191b72/LICENSE) |
| LeanSearchClient | `4fb58e749ef3` | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9/LICENSE) |
| importGraph | `8370c640afcd` | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0/LICENSE) |
| proofwidgets | `2f0f3520daea` | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203/LICENSE) |
| aesop | `66ff77cf0c4c` | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a/LICENSE) |
| Qq | `ff055a2fcc83` | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/ff055a2fcc835935e0ae607339b455a5f5896b4b/LICENSE) |
| batteries | `b4b25a3886a1` | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/b4b25a3886a16daacaf6615c2eea7170a6e8f458/LICENSE) |
| Cli | `50810f72af76` | [MIT](https://github.com/leanprover/lean4-cli/blob/50810f72af7618bee62fe9800dc26e806c188703/LICENSE) |

## Formalizations consulted

| Repository | Scope of review |
| --- | --- |
| [Armstrong and Bou-Rabee, FPP-variance](https://github.com/nitromannitol/FPP-variance/blob/95ee324efc21343ba0149ef092418dffaf728ace/IsotropicVariance/Infra/TimeConstant/Fekete.lean) | Compared the real-time subadditive argument with the [superadditive speed proof](KPZ/Speed.lean). |
| [FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations/tree/b2064d14d9cbde80b6406c311108ebe90cc466c4) | Fluctuation and curvature bounds for first-passage percolation.  Also consulted the [landscape branch](https://github.com/scottnarmstrong/FPP-fluctuations/tree/511af63a071d31fc482c2f69178094cffc2963de/lean/FPPFluctuations/Landscape/Main/Lattice) for interpolation of lattice fields and compact-open tightness, and the [limit composition proof](https://github.com/scottnarmstrong/FPP-fluctuations/blob/b2064d14d9cbde80b6406c311108ebe90cc466c4/lean/FPPFluctuations/Arr/Abstract/Limit/Composition.lean) for §19.4. |
| [ATLAS, finite stochastic order](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Probability/StochasticOrder/StrassenFinite.lean) | Compared the two finite Strassen statements after locating the proof through [Jack McCarthy’s index](https://trough.jackmccarthy.org/roadmap/atlas/analysis-probability/probability/part-01/correlation-inequalities/stochastic-domination-and-strassen-s-theorem/index.html). |
| [Janjigian, LPP](https://github.com/cjanjigi/LPP/tree/aed266c9cd28dde9f8b1744603dd37621472c0f7) | Martin’s tail integral for shape estimates and path geometry.  For disjoint occurrence, compared the [BK guide](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/docs/guides/bk-1985.md), [Theorem 3.3](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/ProbabilityBasics/Foundations/BK/Theorem33.lean), [finite products](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/ProbabilityBasics/Foundations/BK/Finite.lean), and [the Bernoulli proof](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/ProbabilityBasics/Frozen/Foundations/BK/VdBKDisjointOccurrence.lean) with Theorem 1.6. |
| [cjanjigi/KPZ](https://github.com/cjanjigi/KPZ/tree/a53033792dac607210b2eeed332135701c603dbc) | Directed polymers, Brownian motion, and the landscape |
| [AbelCz/kpz-fixed-point-uniqueness](https://github.com/AbelCz/kpz-fixed-point-uniqueness/tree/6e8b0f1b0608af2047f21e365bf9ef4602ec0edc) | KPZ fixed-point uniqueness and its hypotheses |
| [chenle02/airy1-gumbel-lean](https://github.com/chenle02/airy1-gumbel-lean/tree/3ede111e78e8b55f663a308de0329c5fede96eae) | The Airy₁ process and its one-point law |
| [cmbant/airy-edge-companion](https://github.com/cmbant/airy-edge-companion/tree/1512aebcedd81d6e2c02aa3f0d0bf015a6ada8db) | Airy edge asymptotics in Fourier analysis |
| [YCL95/six-vertex-airy-lean](https://github.com/YCL95/six-vertex-airy-lean/tree/19a6f99b72aba77183325faea0dc28b352db9f13) | Airy limits for the six-vertex model |
| [lopatto/goe-statistics-levy-public](https://github.com/lopatto/goe-statistics-levy-public/tree/8454f71bcd86db232347aacdb1a52cc1b698906b) | GOE statistics for Lévy matrices |
| [scottnarmstrong/KPZ-directed-landscape](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c) | Directed landscape, GUE edge, and Brownian motion |
| [slink/LeanLevy](https://github.com/slink/LeanLevy/tree/7e73fd9b23ad52956ec2756a815889a783131ce4) | Poisson processes and independent increments |
| [Yin, edge universality of Wigner matrices](https://github.com/JYin80/Lean-WEdgeNS_arXiv-1206.2251/blob/e17aa26215b7a1eef8cf97e6bbfaef2029d1d77b/README.md) | The largest-eigenvalue comparison uses the finite GOE law.  The Tracy–Widom limit remains a separate problem. |
| [Yin, anisotropic local laws](https://github.com/JYin80/Lean-Anisotropic_arXiv-1410.3516/blob/e053d8fdff5a63dfbd476687509e1dc06be98712/README.md) | The Gaussian edge convergence in Corollary 3.19 enters as a hypothesis. |
| [Smooth shifts of the directed landscape](https://github.com/zianyan233/directed-landscape-smooth-shift-singularity/blob/607d9d6bf77a4eed88071f76d85bc489d2c1b619/README.md) | Singularity for the field with an added smooth potential. |
| [Das, He, and Tao, half-space KPZ](https://github.com/sayan-pq/hskpz_bulk/blob/6d381fc4ce64cb8b6afee6690399498ccf7abdd1/README.md) | The Airy sheet and convergence of the half-space KPZ sheet.  The model for §34 uses exponential vertex weights. |

## Background on the result

Jeremy Quastel’s [*The KPZ Fixed Point*](https://epubs.siam.org/doi/10.1137/25M1805643) gives the universality conjecture.  Mathew D. Penrose’s [*Growth and roughness of the interface for ballistic deposition*](https://arxiv.org/abs/math/0608540) and Timothy Sudijono’s [*A Linear Variance Bound for Ballistic Deposition*](https://arxiv.org/abs/2609.24056) give context for the variance assertion.
