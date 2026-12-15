# References in PaperLib’s GOE and Laguerre proofs

The [module annotations](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/annotations/PaperLib) associate these sources with the 31 imported files.  Entries follow the upstream metadata.  The [project source register](../../SOURCES.md) lists the sources consulted for this formalization.

| Module | References |
| --- | --- |
| [ExponentialLogarithm](PaperLib/Analysis/BanachAlgebra/ExponentialLogarithm.lean) | 4, 5, 6, 31 |
| [BlockPerturbation](PaperLib/Analysis/Matrix/BlockPerturbation.lean) | 7, 36, 37, 51 |
| [Interlacing](PaperLib/Analysis/Matrix/Interlacing.lean) | 3, 18, 33, 40, 46, 59, 60 |
| [OperatorNormFrobenius](PaperLib/Analysis/Matrix/OperatorNormFrobenius.lean) | 29, 30, 33, 44 |
| [Airy](PaperLib/Analysis/SpecialFunctions/Airy.lean) | 24, 39, 45, 48, 54 |
| [SpectralConcentration](PaperLib/Probability/RandomMatrix/SpectralConcentration.lean) | 1, 27, 32, 41, 62 |
| [AiryAsymptotics](PaperLib/Probability/RandomMatrixUniversality/AiryAsymptotics.lean) | 1, 9, 10, 28, 55 |
| [AiryFredholm](PaperLib/Probability/RandomMatrixUniversality/AiryFredholm.lean) | 1, 9, 19, 53, 57 |
| [AiryFredholmCore](PaperLib/Probability/RandomMatrixUniversality/AiryFredholmCore.lean) | 1, 9, 19, 53, 55, 57 |
| [AiryGoeDet](PaperLib/Probability/RandomMatrixUniversality/AiryGoeDet.lean) | 1, 9, 19, 43, 57 |
| [AiryGoeFactor](PaperLib/Probability/RandomMatrixUniversality/AiryGoeFactor.lean) | 1, 9, 19, 43, 57 |
| [AiryGoeIdentities](PaperLib/Probability/RandomMatrixUniversality/AiryGoeIdentities.lean) | 1, 9, 19, 53, 57 |
| [AiryGoeOde](PaperLib/Probability/RandomMatrixUniversality/AiryGoeOde.lean) | 1, 9, 19, 47, 53, 57 |
| [AiryHankelIter](PaperLib/Probability/RandomMatrixUniversality/AiryHankelIter.lean) | 1, 9, 19, 43, 57 |
| [AiryContour](PaperLib/Probability/RandomMatrixUniversality/BBP/AiryContour.lean) | 20, 25, 39, 58 |
| [LaguerreAiry](PaperLib/Probability/RandomMatrixUniversality/BBP/LaguerreAiry.lean) | 8, 10, 23, 38, 52 |
| [LaguerreContour](PaperLib/Probability/RandomMatrixUniversality/BBP/LaguerreContour.lean) | 10, 23, 34, 35, 52 |
| [LaguerrePoly](PaperLib/Probability/RandomMatrixUniversality/BBP/LaguerrePoly.lean) | 2, 23, 34, 35, 52 |
| [LaguerreSaddle](PaperLib/Probability/RandomMatrixUniversality/BBP/LaguerreSaddle.lean) | 8, 10, 23, 52 |
| [DysonAiryEdge](PaperLib/Probability/RandomMatrixUniversality/DysonAiryEdge.lean) | 1, 12, 17, 21, 55, 56 |
| [FredholmDet](PaperLib/Probability/RandomMatrixUniversality/FredholmDet.lean) | 1, 22, 26, 49, 55 |
| [FredholmDyadic](PaperLib/Probability/RandomMatrixUniversality/FredholmDyadic.lean) | 22, 26, 49, 57 |
| [GOEDensity](PaperLib/Probability/RandomMatrixUniversality/GOEDensity.lean) | 1, 11, 14, 20, 42 |
| [GOEEdgeLimit](PaperLib/Probability/RandomMatrixUniversality/GOEEdgeLimit.lean) | 1, 9, 19, 20, 57 |
| [GOEFredholm](PaperLib/Probability/RandomMatrixUniversality/GOEFredholm.lean) | 9, 14, 20, 42, 57 |
| [GOEPfaffian](PaperLib/Probability/RandomMatrixUniversality/GOEPfaffian.lean) | 1, 14, 20, 42, 57 |
| [GOETridiagonal](PaperLib/Probability/RandomMatrixUniversality/GOETridiagonal.lean) | 1, 11, 20, 61 |
| [HermiteContour](PaperLib/Probability/RandomMatrixUniversality/HermiteContour.lean) | 10, 13, 20, 50, 55, 57 |
| [HermiteEdge](PaperLib/Probability/RandomMatrixUniversality/HermiteEdge.lean) | 10, 13, 20, 50, 55, 57 |
| [HermiteKernel](PaperLib/Probability/RandomMatrixUniversality/HermiteKernel.lean) | 10, 13, 20, 50, 55, 57 |
| [WignerEnsemble](PaperLib/Probability/RandomMatrixUniversality/WignerEnsemble.lean) | 1, 15, 16, 17, 42, 53, 62 |

## Bibliography

1. Anderson, Guionnet, Zeitouni.  [An Introduction to Random Matrices](https://doi.org/10.1017/cbo9780511801334).
2. Askey.  [Orthogonal Polynomials and Special Functions](https://doi.org/10.1137/1.9781611970470).
3. Bhatia.  [Matrix Analysis](https://doi.org/10.1007/978-1-4612-0653-8).
4. Bonsall, Duncan.  [Complete Normed Algebras](https://openalex.org/W212161842).
5. Conway.  [A Course in Functional Analysis](https://openalex.org/W4293259004).
6. Dales.  [Banach Algebras and Automatic Continuity](https://openalex.org/W2119357458).
7. Davis, Kahan.  [The Rotation of Eigenvectors by a Perturbation. III](https://doi.org/10.1137/0707001).
8. Dehesa, Yáñez, Aptekarev, Buyarov.  [Strong asymptotics of Laguerre polynomials and information entropies of two-dimensional harmonic oscillator and one-dimensional Coulomb potentials](https://doi.org/10.1063/1.532238).
9. Deift, Gioev.  [Random Matrix Theory: Invariant Ensembles and Universality](https://doi.org/10.1090/cln/018).
10. Deift.  [Orthogonal Polynomials and Random Matrices: A Riemann-Hilbert Approach](https://doi.org/10.1090/cln/003).
11. Dumitriu, Edelman.  [Matrix models for beta ensembles](https://doi.org/10.1063/1.1507823).
12. Dyson.  [A Brownian-Motion Model for the Eigenvalues of a Random Matrix](https://doi.org/10.1063/1.1703862).
13. Dyson.  [Correlations between eigenvalues of a random matrix](https://doi.org/10.1007/bf01646824).
14. Dyson.  [Statistical Theory of the Energy Levels of Complex Systems. I](https://doi.org/10.1063/1.1703773).
15. Erdős, Knowles, Yau, Yin.  [The local semicircle law for a general class of random matrices](https://doi.org/10.1214/ejp.v18-2473).
16. Erdős, Yau, Yin.  [Rigidity of eigenvalues of generalized Wigner matrices](https://doi.org/10.1016/j.aim.2011.12.010).
17. Erdős, Yau.  [A Dynamical Approach to Random Matrix Theory](https://doi.org/10.1090/cln/028).
18. Fan.  [On a Theorem of Weyl Concerning Eigenvalues of Linear Transformations I](https://doi.org/10.1073/pnas.35.11.652).
19. Ferrari, Spohn.  [A determinantal formula for the GOE Tracy–Widom distribution](https://doi.org/10.1088/0305-4470/38/33/l02).
20. Forrester.  [Log-Gases and Random Matrices (LMS-34)](https://doi.org/10.1515/9781400835416).
21. Forrester.  [The spectrum edge of random matrix ensembles](https://doi.org/10.1016/0550-3213(93)90126-a).
22. Fredholm.  [Sur une classe d'équations fonctionnelles](https://doi.org/10.1007/bf02421317).
23. Frenzen, Wong.  [Uniform Asymptotic Expansions of Laguerre Polynomials](https://doi.org/10.1137/0519087).
24. Gil, Segura, Temme.  [Numerical Methods for Special Functions](https://doi.org/10.1137/1.9780898717822).
25. Gil, Segura, Temme.  [On nonoscillating integrals for computing inhomogeneous Airy functions](https://doi.org/10.1090/s0025-5718-00-01268-0).
26. Gohberg, Goldberg, Krupnik.  [Traces and Determinants of Linear Operators](https://doi.org/10.1007/978-3-0348-8401-3).
27. Guionnet.  [Large Random Matrices: Lectures on Macroscopic Asymptotics](https://doi.org/10.1007/978-3-540-69897-5).
28. Hastings, McLeod.  [A boundary value problem associated with the second Painlevé transcendent and the Korteweg-de Vries equation](https://doi.org/10.1007/bf00283254).
29. Higham.  [Accuracy and Stability of Numerical Algorithms](https://doi.org/10.1137/1.9780898718027).
30. Higham.  [Functions of Matrices](https://doi.org/10.1137/1.9780898717778).
31. Hille, Phillips.  [Functional Analysis and Semi-groups](https://openalex.org/W1492498476).
32. Hoeffding.  [Probability Inequalities for Sums of Bounded Random Variables](https://doi.org/10.1080/01621459.1963.10500830).
33. Horn, Johnson.  [Matrix Analysis](https://doi.org/10.1017/cbo9781139020411).
34. Ismail.  [Classical and Quantum Orthogonal Polynomials in One Variable](https://doi.org/10.1017/cbo9781107325982).
35. Johnstone.  [On the distribution of the largest eigenvalue in principal components analysis](https://doi.org/10.1214/aos/1009210544).
36. Kahan.  [Spectra of nearly Hermitian matrices](https://doi.org/10.1090/s0002-9939-1975-0369394-5).
37. Kato.  [Perturbation Theory for Linear Operators](https://doi.org/10.1007/978-3-642-66282-9).
38. Lysov, Wielonsky.  [Strong Asymptotics for Multiple Laguerre Polynomials](https://doi.org/10.1007/s00365-006-0648-1).
39. Magnus, Oberhettinger, Soni.  [Formulas and Theorems for the Special Functions of Mathematical Physics](https://doi.org/10.1007/978-3-662-11761-3).
40. Marshall, Olkin, Arnold.  [Inequalities: Theory of Majorization and Its Applications](https://doi.org/10.1007/978-0-387-68276-1).
41. McDiarmid.  [On the method of bounded differences](https://doi.org/10.1017/cbo9781107359949.008).
42. Mehta.  [Random Matrices and the Statistical Theory of Energy Levels](https://doi.org/10.1016/c2013-0-12505-6).
43. Mehta.  [Random Matrices](https://doi.org/10.1016/c2009-0-22297-5).
44. Meyer.  [Matrix Analysis and Applied Linear Algebra](https://doi.org/10.1137/1.9780898719512).
45. Nikiforov, Uvarov.  [Special Functions of Mathematical Physics](https://doi.org/10.1007/978-1-4757-1595-8).
46. Parlett.  [The Symmetric Eigenvalue Problem](https://doi.org/10.1137/1.9781611971163).
47. Sasamoto.  [Spatial correlations of the 1D KPZ surface on a flat substrate](https://doi.org/10.1088/0305-4470/38/33/l01).
48. Schulten, Anderson, Gordon.  [An algorithm for the evaluation of the complex Airy functions](https://doi.org/10.1016/0021-9991(79)90062-7).
49. Simon.  [Trace Ideals and Their Applications](https://doi.org/10.1090/surv/120).
50. Soshnikov.  [Gaussian Fluctuation for the Number of Particles in Airy, Bessel, Sine, and Other Determinantal Random Point Fields](https://doi.org/10.1023/a:1018672622921).
51. Stewart.  [Error and Perturbation Bounds for Subspaces Associated with Certain Eigenvalue Problems](https://doi.org/10.1137/1015095).
52. Szegő.  [Orthogonal Polynomials](https://doi.org/10.1090/coll/023).
53. Tao.  [Topics in Random Matrix Theory](https://doi.org/10.1090/gsm/132).
54. Temme.  [Special Functions](https://doi.org/10.1002/9781118032572).
55. Tracy, Widom.  [Level-spacing distributions and the Airy kernel](https://doi.org/10.1007/bf02100489).
56. Tracy, Widom.  [Level-spacing distributions and the Airy kernel](https://doi.org/10.1016/0370-2693(93)91114-3).
57. Tracy, Widom.  [On orthogonal and symplectic matrix ensembles](https://doi.org/10.1007/bf02099545).
58. Vallée, Soares, de Izarra.  [An integral representation for the product of Airy functions](https://doi.org/10.1007/pl00001464).
59. Weyl.  [Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller Differentialgleichungen (mit einer Anwendung auf die Theorie der Hohlraumstrahlung)](https://doi.org/10.1007/bf01456804).
60. Wielandt.  [An extremum property of sums of eigenvalues](https://doi.org/10.1090/s0002-9939-1955-0067842-9).
61. Wigner.  [Characteristic Vectors of Bordered Matrices With Infinite Dimensions](https://doi.org/10.2307/1970079).
62. Wigner.  [On the Distribution of the Roots of Certain Symmetric Matrices](https://doi.org/10.2307/1970008).
