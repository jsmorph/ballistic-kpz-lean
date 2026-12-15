# References in PaperLib’s GOE proof

The [module annotations](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/annotations/PaperLib) associate these sources with the 26 imported files.  Entries follow the upstream metadata.  The [project source register](../../SOURCES.md) lists the sources consulted for this formalization.

| Module | References |
| --- | --- |
| [ExponentialLogarithm](PaperLib/Analysis/BanachAlgebra/ExponentialLogarithm.lean) | 3, 4, 5, 27 |
| [BlockPerturbation](PaperLib/Analysis/Matrix/BlockPerturbation.lean) | 6, 30, 31, 44 |
| [Interlacing](PaperLib/Analysis/Matrix/Interlacing.lean) | 2, 16, 29, 33, 39, 50, 51 |
| [OperatorNormFrobenius](PaperLib/Analysis/Matrix/OperatorNormFrobenius.lean) | 25, 26, 29, 37 |
| [Airy](PaperLib/Analysis/SpecialFunctions/Airy.lean) | 21, 32, 38, 41, 46 |
| [SpectralConcentration](PaperLib/Probability/RandomMatrix/SpectralConcentration.lean) | 1, 23, 28, 34, 53 |
| [AiryAsymptotics](PaperLib/Probability/RandomMatrixUniversality/AiryAsymptotics.lean) | 1, 7, 8, 24, 47 |
| [AiryFredholm](PaperLib/Probability/RandomMatrixUniversality/AiryFredholm.lean) | 1, 7, 17, 45, 49 |
| [AiryFredholmCore](PaperLib/Probability/RandomMatrixUniversality/AiryFredholmCore.lean) | 1, 7, 17, 45, 47, 49 |
| [AiryGoeDet](PaperLib/Probability/RandomMatrixUniversality/AiryGoeDet.lean) | 1, 7, 17, 36, 49 |
| [AiryGoeFactor](PaperLib/Probability/RandomMatrixUniversality/AiryGoeFactor.lean) | 1, 7, 17, 36, 49 |
| [AiryGoeIdentities](PaperLib/Probability/RandomMatrixUniversality/AiryGoeIdentities.lean) | 1, 7, 17, 45, 49 |
| [AiryGoeOde](PaperLib/Probability/RandomMatrixUniversality/AiryGoeOde.lean) | 1, 7, 17, 40, 45, 49 |
| [AiryHankelIter](PaperLib/Probability/RandomMatrixUniversality/AiryHankelIter.lean) | 1, 7, 17, 36, 49 |
| [DysonAiryEdge](PaperLib/Probability/RandomMatrixUniversality/DysonAiryEdge.lean) | 1, 10, 15, 19, 47, 48 |
| [FredholmDet](PaperLib/Probability/RandomMatrixUniversality/FredholmDet.lean) | 1, 20, 22, 42, 47 |
| [FredholmDyadic](PaperLib/Probability/RandomMatrixUniversality/FredholmDyadic.lean) | 20, 22, 42, 49 |
| [GOEDensity](PaperLib/Probability/RandomMatrixUniversality/GOEDensity.lean) | 1, 9, 12, 18, 35 |
| [GOEEdgeLimit](PaperLib/Probability/RandomMatrixUniversality/GOEEdgeLimit.lean) | 1, 7, 17, 18, 49 |
| [GOEFredholm](PaperLib/Probability/RandomMatrixUniversality/GOEFredholm.lean) | 7, 12, 18, 35, 49 |
| [GOEPfaffian](PaperLib/Probability/RandomMatrixUniversality/GOEPfaffian.lean) | 1, 12, 18, 35, 49 |
| [GOETridiagonal](PaperLib/Probability/RandomMatrixUniversality/GOETridiagonal.lean) | 1, 9, 18, 52 |
| [HermiteContour](PaperLib/Probability/RandomMatrixUniversality/HermiteContour.lean) | 8, 11, 18, 43, 47, 49 |
| [HermiteEdge](PaperLib/Probability/RandomMatrixUniversality/HermiteEdge.lean) | 8, 11, 18, 43, 47, 49 |
| [HermiteKernel](PaperLib/Probability/RandomMatrixUniversality/HermiteKernel.lean) | 8, 11, 18, 43, 47, 49 |
| [WignerEnsemble](PaperLib/Probability/RandomMatrixUniversality/WignerEnsemble.lean) | 1, 13, 14, 15, 35, 45, 53 |

## Bibliography

1. Anderson, Guionnet, Zeitouni.  [An Introduction to Random Matrices](https://doi.org/10.1017/cbo9780511801334).
2. Bhatia.  [Matrix Analysis](https://doi.org/10.1007/978-1-4612-0653-8).
3. Bonsall, Duncan.  [Complete Normed Algebras](https://openalex.org/W212161842).
4. Conway.  [A Course in Functional Analysis](https://openalex.org/W4293259004).
5. Dales.  [Banach Algebras and Automatic Continuity](https://openalex.org/W2119357458).
6. Davis, Kahan.  [The Rotation of Eigenvectors by a Perturbation. III](https://doi.org/10.1137/0707001).
7. Deift, Gioev.  [Random Matrix Theory: Invariant Ensembles and Universality](https://doi.org/10.1090/cln/018).
8. Deift.  [Orthogonal Polynomials and Random Matrices: A Riemann-Hilbert Approach](https://doi.org/10.1090/cln/003).
9. Dumitriu, Edelman.  [Matrix models for beta ensembles](https://doi.org/10.1063/1.1507823).
10. Dyson.  [A Brownian-Motion Model for the Eigenvalues of a Random Matrix](https://doi.org/10.1063/1.1703862).
11. Dyson.  [Correlations between eigenvalues of a random matrix](https://doi.org/10.1007/bf01646824).
12. Dyson.  [Statistical Theory of the Energy Levels of Complex Systems. I](https://doi.org/10.1063/1.1703773).
13. Erdős, Knowles, Yau, Yin.  [The local semicircle law for a general class of random matrices](https://doi.org/10.1214/ejp.v18-2473).
14. Erdős, Yau, Yin.  [Rigidity of eigenvalues of generalized Wigner matrices](https://doi.org/10.1016/j.aim.2011.12.010).
15. Erdős, Yau.  [A Dynamical Approach to Random Matrix Theory](https://doi.org/10.1090/cln/028).
16. Fan.  [On a Theorem of Weyl Concerning Eigenvalues of Linear Transformations I](https://doi.org/10.1073/pnas.35.11.652).
17. Ferrari, Spohn.  [A determinantal formula for the GOE Tracy–Widom distribution](https://doi.org/10.1088/0305-4470/38/33/l02).
18. Forrester.  [Log-Gases and Random Matrices (LMS-34)](https://doi.org/10.1515/9781400835416).
19. Forrester.  [The spectrum edge of random matrix ensembles](https://doi.org/10.1016/0550-3213(93)90126-a).
20. Fredholm.  [Sur une classe d'équations fonctionnelles](https://doi.org/10.1007/bf02421317).
21. Gil, Segura, Temme.  [Numerical Methods for Special Functions](https://doi.org/10.1137/1.9780898717822).
22. Gohberg, Goldberg, Krupnik.  [Traces and Determinants of Linear Operators](https://doi.org/10.1007/978-3-0348-8401-3).
23. Guionnet.  [Large Random Matrices: Lectures on Macroscopic Asymptotics](https://doi.org/10.1007/978-3-540-69897-5).
24. Hastings, McLeod.  [A boundary value problem associated with the second Painlevé transcendent and the Korteweg-de Vries equation](https://doi.org/10.1007/bf00283254).
25. Higham.  [Accuracy and Stability of Numerical Algorithms](https://doi.org/10.1137/1.9780898718027).
26. Higham.  [Functions of Matrices](https://doi.org/10.1137/1.9780898717778).
27. Hille, Phillips.  [Functional Analysis and Semi-groups](https://openalex.org/W1492498476).
28. Hoeffding.  [Probability Inequalities for Sums of Bounded Random Variables](https://doi.org/10.1080/01621459.1963.10500830).
29. Horn, Johnson.  [Matrix Analysis](https://doi.org/10.1017/cbo9781139020411).
30. Kahan.  [Spectra of nearly Hermitian matrices](https://doi.org/10.1090/s0002-9939-1975-0369394-5).
31. Kato.  [Perturbation Theory for Linear Operators](https://doi.org/10.1007/978-3-642-66282-9).
32. Magnus, Oberhettinger, Soni.  [Formulas and Theorems for the Special Functions of Mathematical Physics](https://doi.org/10.1007/978-3-662-11761-3).
33. Marshall, Olkin, Arnold.  [Inequalities: Theory of Majorization and Its Applications](https://doi.org/10.1007/978-0-387-68276-1).
34. McDiarmid.  [On the method of bounded differences](https://doi.org/10.1017/cbo9781107359949.008).
35. Mehta.  [Random Matrices and the Statistical Theory of Energy Levels](https://doi.org/10.1016/c2013-0-12505-6).
36. Mehta.  [Random Matrices](https://doi.org/10.1016/c2009-0-22297-5).
37. Meyer.  [Matrix Analysis and Applied Linear Algebra](https://doi.org/10.1137/1.9780898719512).
38. Nikiforov, Uvarov.  [Special Functions of Mathematical Physics](https://doi.org/10.1007/978-1-4757-1595-8).
39. Parlett.  [The Symmetric Eigenvalue Problem](https://doi.org/10.1137/1.9781611971163).
40. Sasamoto.  [Spatial correlations of the 1D KPZ surface on a flat substrate](https://doi.org/10.1088/0305-4470/38/33/l01).
41. Schulten, Anderson, Gordon.  [An algorithm for the evaluation of the complex Airy functions](https://doi.org/10.1016/0021-9991(79)90062-7).
42. Simon.  [Trace Ideals and Their Applications](https://doi.org/10.1090/surv/120).
43. Soshnikov.  [Gaussian Fluctuation for the Number of Particles in Airy, Bessel, Sine, and Other Determinantal Random Point Fields](https://doi.org/10.1023/a:1018672622921).
44. Stewart.  [Error and Perturbation Bounds for Subspaces Associated with Certain Eigenvalue Problems](https://doi.org/10.1137/1015095).
45. Tao.  [Topics in Random Matrix Theory](https://doi.org/10.1090/gsm/132).
46. Temme.  [Special Functions](https://doi.org/10.1002/9781118032572).
47. Tracy, Widom.  [Level-spacing distributions and the Airy kernel](https://doi.org/10.1007/bf02100489).
48. Tracy, Widom.  [Level-spacing distributions and the Airy kernel](https://doi.org/10.1016/0370-2693(93)91114-3).
49. Tracy, Widom.  [On orthogonal and symplectic matrix ensembles](https://doi.org/10.1007/bf02099545).
50. Weyl.  [Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller Differentialgleichungen (mit einer Anwendung auf die Theorie der Hohlraumstrahlung)](https://doi.org/10.1007/bf01456804).
51. Wielandt.  [An extremum property of sums of eigenvalues](https://doi.org/10.1090/s0002-9939-1955-0067842-9).
52. Wigner.  [Characteristic Vectors of Bordered Matrices With Infinite Dimensions](https://doi.org/10.2307/1970079).
53. Wigner.  [On the Distribution of the Roots of Certain Symmetric Matrices](https://doi.org/10.2307/1970008).
