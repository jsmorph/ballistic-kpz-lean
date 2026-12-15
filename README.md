# KPZ scaling for ballistic deposition in Lean 4.36

This repository formalizes [Theorem 1.1](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L80-L98) of the [research draft](https://github.com/jameshstephens/ballistic-kpz) directed by James Stephens.  For a flat initial surface on the infinite line, the scaled height $(h_0(t)-vt)/t^{1/3}$ converges in distribution and in every fixed moment to $a\xi_1$, where $v,a>0$ and $\xi_1$ has the GOE Tracy–Widom distribution.

The [source register](SOURCES.md) credits proof ideas and Lean code, with file inventories, revisions, and licenses.  The proof uses [PaperLib’s GOE edge limit](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/RandomMatrixUniversality/GOEEdgeLimit.lean#L922-L930), [Le Chen’s right-tail asymptotic](https://github.com/chenle02/rmt-foundations-lean/blob/11ad927a9ff0bc7eee8648333dd8e81769603cd0/RMTFoundations/TracyWidom/TW1SharpRightTail.lean#L74-L81), and [Scott Armstrong’s library for random fields](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/FieldProbability).  It adapts the [point-to-line argument of Bisi and Zygouras](https://arxiv.org/abs/1711.05120v2).

The [annotated paper (PDF)](ballistic-kpz-lean.pdf) links statements in the draft to Lean declarations at the earlier commit [4585fdc](https://github.com/jsmorph/ballistic-kpz-lean/tree/4585fdc3afbc2dea30367ba32f85220b0119723f).  Pages 3–4 index differences in scope and proof.

The [development journal](devnotes.md) records proof choices, including the [point-to-line proof of the GOE limit](devnotes.md#point-to-line-exponential-passage) in §34.

The [build instructions](#build) cover Theorem 1.1 with the Poisson clock model, the full development through §40, and the separate computation for the stronger speed bound in Proposition 3.1.

## Verification

Lean 4.36.0 with Mathlib v4.36.0 built the project in a [clean checkout of 4585fdc](https://github.com/jsmorph/ballistic-kpz-lean/tree/4585fdc3afbc2dea30367ba32f85220b0119723f).  The [axiom audit](Audit.lean) found only `propext`, `Classical.choice`, and `Quot.sound`.  [Kernel replay](Replay.lean) checked 118,563 declarations for 116 results, including Theorems 1.1 and 40.1.  [Theorem 1.1 alone](devnotes.md#clean-checkout-of-theorem-11) required 107,191 declarations.

[Nanoda 0.4.17](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27) checked 108,836 declarations for 16 results, including Theorem 1.1, at [d9e7564](https://github.com/jsmorph/ballistic-kpz-lean/tree/d9e75640c8f8cf8f995889ce8e1edbfcfbb04b02).  It reported zero type errors and [one error printing the axioms](devnotes.md#kernel-replay).

## Status

[Theorem 1.1](KPZ/Theorem.lean#L14) has no hypotheses.  It uses the [infinite-line height and Gaussian matrix definition of the GOE law](KPZ/OnePoint.lean).  [`KPZ.ClockPath.flat_poisson`](KPZ/ClockPath/General.lean#L59) applies to any right-continuous solution driven by independent rate-one Poisson clocks.

[`KPZ.flat_asymptotics`](KPZ/Theorem.lean#L17) gives the mean expansion, variance asymptotic, and absolute moments for every real order $p\ge 0$.

The checklist covers Theorem 1.1 and related results.  Some intermediate lemmas have only special cases in Lean.  The [paper-lemmas branch](https://github.com/jsmorph/ballistic-kpz-lean/tree/paper-lemmas) adds results from §§5, 14, 23, and 26.

- [x] [Independent rate-one Poisson processes](KPZ/ClockPath/Counts.lean), [their joint law](KPZ/ClockPath/Poisson.lean), and an [adapted solution](KPZ/ClockPath/Adapted.lean).
- [x] [Path formula](KPZ/Deposition.lean), [duality](KPZ/Height.lean), [updates at every ring](KPZ/ClockPath/Dynamics.lean), and [pathwise uniqueness](KPZ/ClockPath/Uniqueness.lean) (§2).
- [x] [Path depth](KPZ/Depth.lean), finite moments, and convergence to the speed [in probability and in $L^1$](KPZ/LawOfLargeNumbers.lean) and [almost surely at all sites](KPZ/ClockPath/StrongLaw.lean).
- [x] [Gaussian matrix normalization and uniqueness of the edge law](KPZ/GOE.lean).
- [x] [GOE matrix limit](KPZ/GOE/Limit.lean), positive variance, finite moments, and the logarithmic right tail.
- [x] [Passage times](KPZ/MeanPassageTimes.lean) and [scores](KPZ/Scores.lean) (§2).
- [x] [$v\ge 1.951157$](KPZ/SpeedBound.lean) from 2,273 states and [$v\ge 2.004877$](KPZ/Folded/Fourteen.lean) from 511,958 states (Proposition 3.1).
- [x] [Edge gap](KPZ/EdgeGap.lean) $g(a)+|a|\le v(1)<2.94<v+1$ (§4).
- [x] [Interior differentiability](KPZ/InteriorDifferentiability.lean) of $g$ and $v(p)>v(0)$ for $p\ne0$ (§5).
- [x] [Stationary mean-zero slopes with current $v$](KPZ/Equilibrium/Theorem.lean) (§6).
- [x] [Shape separation and polynomial variance growth](KPZ/ShapeSeparation.lean), [selected paths](KPZ/SelectedPaths/Rules.lean), and [symmetric truncation of the road cost](KPZ/SelectedPaths/Levels.lean) (§§7–16).
- [x] [Pressure limit](KPZ/Pressure.lean), [inverse scale bound](KPZ/Quadratic.lean), [exponential moments](KPZ/EndpointMoments/Theorem.lean), [speed bound on subpaths](KPZ/Avoidance/Theorem.lean), [centered moments](KPZ/Baseline/Theorem.lean), [signed barriers](KPZ/Barrier/Continuous/Theorem.lean), [box estimates](KPZ/BoxBounds/Maximum.lean), [continuity in probability](KPZ/BoxBounds/Continuity.lean), and [slab fluctuations](KPZ/SlabGraph/Theorem.lean) (§17).
- [x] [Power bounds on height and width, mean deficits, and variances](KPZ/Gain/Theorem.lean), [strip moments](KPZ/StripMoments/Theorem.lean), [box estimates](KPZ/EnvelopeBoxes/Theorem.lean), [time comparison](KPZ/TimeDelay/Theorem.lean), [confined return paths](KPZ/ScaleContact/Theorem.lean), and [centered moments in a bin](KPZ/EnvelopeMarks/Theorem.lean) (§18).
- [x] [Mean error](KPZ/SharpMean/Theorem.lean), [shape bounds and motion at all real cuts in the interpolated units](KPZ/EnvelopeMotion/Theorem.lean), [passage field limit](KPZ/Intrinsic/FieldLimit.lean), [favorable and unfavorable intervals](KPZ/Response/Unfavorable/Envelope.lean), [stationarity](KPZ/Profiles/Theorem.lean), and [spatial mixing](KPZ/Mixing/Theorem.lean) (§§19–21).
- [x] [Conditional comparison after observing a path](KPZ/ObservedPaths/Outside.lean), [multiscale meeting](KPZ/Response/NestTheorem.lean), and [local exchange](KPZ/Encounter/Local.lean) (§§22–30).
- [x] [Finite-time and stationary variance increments](KPZ/Delay/Uniform/Theorem.lean) (Theorem 25.1), [positive variance rate](KPZ/Brownian/FromLocal.lean), [equivalence of the lattice tests](KPZ/StationaryTests/Theorem.lean) (Propositions 20.3 and 31.1), and [Brownian limit with mixed moments](KPZ/StationaryLimit/Theorem.lean) (Theorem 32.1).
- [x] [Regular variation and the GOE scale](KPZ/RegularLoss/Standard.lean) $a^3=V_*^2/(16\chi)$ (Theorem 33.1), [reverse transition, current derivatives, and operator equality](KPZ/Unpinned/Comparison.lean), [jump identity](KPZ/ThreeJump/Formal.lean), [gap movement](KPZ/GapMove/Theorem.lean), [flat exponential limit](KPZ/Triangle/Limit.lean), and [identification of the flat maximum](KPZ/Flat/Comparison.lean) (§§33–36).
- [x] [Pressure error and regular variation](KPZ/Slabs/Pressure.lean) (§37).
- [x] [Second derivative under a tilt](KPZ/ResponseTilt/Limit.lean), [Gaussian response asymptotic](KPZ/Response/Asymptotic.lean), and [doubling estimate](KPZ/Response/Doubling.lean) (§§38–39).
- [x] [Scale limits](KPZ/OnePoint/Coefficient.lean), [fixed coefficient](KPZ/ResponseTilt/Theorem.lean) $a^3=\kappa V_*^2/8$, [integer thresholds](KPZ/OnePoint/Distribution.lean), [standard deviation units](KPZ/OnePoint/Deviation.lean), [fixed units for the flat marginal](KPZ/OnePoint/Units.lean), and [Theorem 1.1 for independent Poisson clocks](KPZ/ClockPath/General.lean).

[Theorem 40.1 and Corollary 40.2](KPZ/JointLimit.lean) give joint convergence of the deposition field, the flat profile, and the point-source profile at real scales.  The [verification plan](devnotes.md#verification-plan-for-the-joint-limit) compares the [finite-wedge definition](vendor/kpz-directed-landscape/KPZDirectedLandscape/Frozen/Defs/IsDLLaw.lean) with the Airy-sheet definition.  The same field gives both profile laws, $2^{1/3}\mathcal A_1(2^{-2/3}y)$ for [flat input](KPZ/AiryOne/Law.lean) and $\mathcal A_2(y)$ for the [point source after parabolic correction](KPZ/PointSource/Airy.lean).  The probability of an [unreachable interpolation corner](KPZ/Landscape/Reach.lean) tends to zero on each compact set with $s<t$.

## Proof dependencies

```mermaid
flowchart TD
    clocks["Proved · §2<br/>Independent Poisson histories"]:::proved
    clockProcess["Proved · §2<br/>Poisson clocks and<br/>unique height evolution"]:::proved
    paths["Proved · §2<br/>Path formula, duality,<br/>depth bound, and moments"]:::proved
    box["Proved · §2<br/>Hitting times in finite boxes<br/>and on the infinite line"]:::proved
    speed["Proved · §2<br/>Law of large numbers<br/>1 ≤ v ≤ 3e"]:::proved
    split["Proved · §2<br/>Exact path split and<br/>doubling estimate for μ"]:::proved
    shape["Proved · Theorem 2.1<br/>Mean shape error and<br/>passage-time concentration"]:::proved
    profile["Proved · §2<br/>v = 1/f(0,1), concavity of g<br/>and chord bounds"]:::proved
    scores["Proved · Corollary 2.2<br/>Interior scores, free lower tail<br/>and mean deficit"]:::proved
    cycle["Proved · Proposition 3.1<br/>v ≥ 1.951157 and v ≥ 2.004877"]:::proved
    tilt["Proved · §4<br/>Tilted moment bound<br/>5,329 states"]:::proved
    flow["Proved · §6<br/>Gradient evolution, symmetries,<br/>and tightness"]:::proved
    edgeGap["Proved · Proposition 4.1<br/>Strict gap at the edge"]:::proved
    dual["Proved · §5<br/>Dual formula for v(p)<br/>and supporting lines"]:::proved
    trial["Proved · §5<br/>Strip independence, short<br/>crossings, and time compression"]:::proved
    count["Proved · §5<br/>Ordered witness count"]:::proved
    fast["Proved · §5<br/>Fast crossings on equal time steps"]:::proved
    records["Proved · §5<br/>Rare lengths and extension<br/>to mesh times"]:::proved
    freeFast["Proved · §5<br/>Fast crossings between<br/>arbitrary grid times"]:::proved
    geometry["Proved · Theorem 5.1<br/>Interior differentiability<br/>and strict tilt bound"]:::proved
    equilibrium["Proved · Theorem 6.1<br/>Stationary mean-zero slopes<br/>and current v"]:::proved
    bits["Proved · §7<br/>Independent bits from<br/>Poisson clocks"]:::proved
    graphMean["Proved · §7<br/>Penalized path maxima and<br/>superadditivity of the mean"]:::proved
    differences["Proved · §7<br/>Bounded differences on<br/>independent layers"]:::proved
    mesh["Proved · §7<br/>Concave penalized shape and<br/>tilted speed in L¹"]:::proved
    planar["Proved · §7<br/>Planar path exchange and<br/>quadrangle inequality"]:::proved
    meshUpper["Proved · Lemma 7.1, upper bounds<br/>Comparison with Poisson speeds"]:::proved
    meshLower["Proved · Lemma 7.1<br/>Shape comparison and<br/>dΛ(199/200) ≥ 1/200 eventually"]:::proved
    defect["Proved · §7<br/>Additive correction and<br/>nonnegative path charges"]:::proved
    periods["Proved · §8<br/>Period charges, cancellation,<br/>and grouping of local paths"]:::proved
    fixedPrice["Proved · Lemma 8.2(ii)<br/>Price bounds for fixed<br/>and increasing penalties"]:::proved
    influence["Proved · Lemma 8.2(i)<br/>Uniform vacancy bound and<br/>covariance inequality"]:::proved
    floor["Proved · Lemma 8.2(i)<br/>Price ≥ 1/24120000"]:::proved
    resize["Proved · Lemma 8.2(iii)<br/>Change of width with C = 3L"]:::proved
    marks["Proved · §9<br/>Local approximation for<br/>transverse marks"]:::proved
    sparse["Proved · §9<br/>Sparse-list inequality<br/>for finite-range fields"]:::proved
    switch["Proved · Lemma 9.1<br/>Local costs and switches<br/>on bounded windows"]:::proved
    common["Proved · Lemma 9.2<br/>Common potential for roads<br/>in a shared strip"]:::proved
    deletion["Proved · §9<br/>Variance by deletion<br/>and simultaneous list bounds"]:::proved
    light["Proved · §9<br/>Junction candidates, finite range,<br/>and tail of order 32"]:::proved
    junction["Proved · §9<br/>Junction costs and<br/>nonnegative mean charge"]:::proved
    connect["Proved · §9<br/>Connections between junctions<br/>in a prescribed corridor"]:::proved
    bands["Proved · §9 comparison<br/>Lattice count and cost of<br/>a detour near a line"]:::proved
    offsets["Proved · §9<br/>Removal of the additive error<br/>by repeating translated lists"]:::proved
    layer["Proved · §9 comparison<br/>Independent layers and<br/>gain from a marked site"]:::proved
    savings["Proved · §9<br/>Increasing chains of savings<br/>and inverse-square tail"]:::proved
    directed["Proved · §9 comparison<br/>Lower bound for chains<br/>by dyadic insertion"]:::proved
    refinement["Proved · §9 comparison<br/>Weighted sums over routes<br/>and upper bound by levels"]:::proved
    greedy["Proved · §§9, 13<br/>Bounded iid weights<br/>from chains to tours"]:::proved
    payment["Proved · §9<br/>Local payment, tail, and<br/>list bound for savings"]:::proved
    permutation["Proved · §9<br/>Lattice permutation and<br/>variation of separated sites"]:::proved
    collisions["Proved · §9<br/>Collision cost above cutoff A<br/>in mean and almost surely"]:::proved
    tests["Proved · §10<br/>Local tests, measurable choice,<br/>and uniform integrability"]:::proved
    compression["Proved · Lemma 9.3<br/>Savings along curves<br/>after a change of coordinates"]:::proved
    repeated["Proved · §10<br/>Buffer costs and<br/>repeated-test inequality"]:::proved
    hull["Proved · §10<br/>Convex attainable region<br/>and support criterion"]:::proved
    realize["Proved · Lemma 10.1<br/>Paths near a given line<br/>and local selection"]:::proved
    entropy["Proved · §9<br/>Entropy and exponential bound<br/>for independent weights"]:::proved
    signs["Proved · §13<br/>Cost of choosing signs<br/>after observing the savings"]:::proved
    lower["Proved · Lemma 10.2<br/>Local price lower bound<br/>and measurable test"]:::proved
    projection["Proved · §11<br/>Projection of short strips<br/>and a bound over all tours"]:::proved
    debit["Proved · §11<br/>Cumulative costs between<br/>contacts along a path"]:::proved
    length["Proved · Lemma 11.1<br/>Path length and negative costs<br/>under a positive support bound"]:::proved
    panels["Proved · Lemma 11.2<br/>Excess on translated and<br/>enlarged intervals"]:::proved
    omitted["Proved · §11<br/>Negative costs on short<br/>collections of intervals"]:::proved
    longPrice["Proved · Proposition 11.4<br/>Long-path price bound<br/>assuming the trace-tail bound"]:::proved
    sheared["Proved · §11<br/>Trace cover from total excess<br/>and displacement"]:::proved
    squares["Proved · §12<br/>Conditional success and<br/>connections between savings"]:::proved
    activation["Proved · §12<br/>Covariance bound for<br/>disjoint trials"]:::proved
    access["Proved · §12<br/>Access to a trial and<br/>replacement between contacts"]:::proved
    misses["Proved · §12<br/>Frequency of failed trials<br/>on paths of bounded variation"]:::proved
    detour["Proved · §12<br/>Comparison with routes outside<br/>the resampled region"]:::proved
    turnsPath["Proved · §12<br/>Measurable path and expected<br/>defect of both routes"]:::proved
    later["Proved · §12<br/>Path price and avoidance<br/>of the resampled region"]:::proved
    slow["Proved · Lemma 12.1<br/>Frequency of slow intervals<br/>under the support bound"]:::proved
    trace["Proved · Proposition 13.1<br/>Trace tail of the later path<br/>and zero price at velocity zero"]:::proved
    orderedPrice["Proved · §13<br/>Cost of separated sites<br/>on an increasing chain"]:::proved
    lists["Proved · Lemma 13.2<br/>Uniform tail bound on lists<br/>from zero cost at zero speed"]:::proved
    adjusted["Proved · §13<br/>Payment for slow connections<br/>and individual savings"]:::proved
    rareGrid["Proved · §13<br/>Sparse failed rectangles<br/>from zero cost at zero speed"]:::proved
    rigid["Proved · §§14–15<br/>Nearly straight paths from<br/>failure of improvement"]:::proved
    walls["Proved · §§14–15<br/>Wall geometry and<br/>mean of truncated link costs"]:::proved
    alarms["Proved · §§14–15<br/>Uniform phase bound under<br/>a positive mean cost"]:::proved
    clipMean["Proved · §14<br/>Small truncated mean<br/>if improvement fails"]:::proved
    routes["Proved · §15<br/>Stationary road from<br/>groups of variable length"]:::proved
    attain["Proved · §13<br/>Support inequalities for<br/>the optimal path"]:::proved
    offer["Proved · §13<br/>Mean cost with a backup<br/>connector in a strip"]:::proved
    repeatLink["Proved · §13<br/>Periodic rule, rounded width,<br/>and expected cost"]:::proved
    packing["Proved · §15<br/>Independent completions<br/>on disjoint strips"]:::proved
    improve["Proved · Proposition 8.3<br/>Price improvement by<br/>any positive factor"]:::proved
    twoPeriods["Proved · Proposition 8.4<br/>One period multiplier<br/>along a subsequence"]:::proved
    direction["Proved · §§8–15<br/>Local road rules and<br/>both price comparisons"]:::proved
    separation["Proved · Theorem 8.1<br/>Power lower bound on<br/>the shape deficit"]:::proved
    atom["Proved · §16<br/>Single-score probability<br/>in a finite box"]:::proved
    spread["Proved · Theorem 16.1<br/>Concentration and a power<br/>lower bound on variance"]:::proved
    freeTail["Proved · §2<br/>Free upper tail"]:::proved
    pressure["Proved · §17<br/>Pressure and β(s) ≤ v√s"]:::proved
    uniformStrip["Proved · §17<br/>Uniform passage estimates<br/>from a positive shape gap"]:::proved
    product["Proved · §17<br/>Geometric failure bound by<br/>revealing reachable sites"]:::proved
    barrierMoments["Proved · §18<br/>Barrier moments for integer<br/>time cuts and vertical strips"]:::proved
    cutProduct["Proved · §17<br/>Product bound at a variable<br/>Poisson time cut"]:::proved
    attach["Proved · §17<br/>Stopping times for<br/>attachment at both ends"]:::proved
    fixedCells["Proved · §17<br/>Passages between fixed cells<br/>at the first failure"]:::proved
    pressureBlocks["Proved · §17<br/>Fixed cells and horizontal<br/>crossing from local bounds"]:::proved
    meanBound["Proved · §17<br/>Central mean estimate<br/>at dyadic times"]:::proved
    returnCost["Proved · §18<br/>Saving at a fixed larger scale<br/>near contact with β"]:::proved
    sublinear["Proved · §18<br/>Sublinear growth of the<br/>dyadic envelope"]:::proved
    edgeCost["Proved · §18<br/>Small mean cost near<br/>the predicted direction"]:::proved
    excessCost["Proved · §18<br/>Suppression of longer crossings<br/>under angular flatness"]:::proved
    nearEdge["Proved · §18<br/>Confined paths and<br/>independent choices of strips"]:::proved
    angular["Proved · §18<br/>Angular drop near contact<br/>with the dyadic envelope"]:::proved
    width["Proved · §17<br/>Width inequalities"]:::proved
    upperRoad["Proved · §17<br/>Upper bound on<br/>the road price"]:::proved
    lowerPanels["Proved · §17<br/>Controlled displacements and<br/>savings on mesh panels"]:::proved
    roadLower["Proved · §17<br/>Lower road price after<br/>a decrease in angular width"]:::proved
    roadBand["Proved · §17<br/>Growth on bands<br/>from road prices"]:::proved
    contact["Proved · §17<br/>Lower power growth of β<br/>and angular contraction"]:::proved
    poincare["Proved · §17<br/>Modified Poincaré inequality<br/>for a finite product"]:::proved
    slabTail["Proved · §18<br/>Full-time tail estimate from<br/>shorter slab estimates"]:::proved
    resample["Proved · §18<br/>Exponential concentration from<br/>single-coordinate changes"]:::proved
    centralTail["Proved · §18<br/>Upper tail, second moment,<br/>and central window bound"]:::proved
    linearPrices["Proved · §18<br/>Near-linear price ratios if<br/>superlinear growth fails"]:::proved
    jump["Proved · §18<br/>Cheap short crossings<br/>under near-linearity"]:::proved
    lossGrowth["Proved · §18<br/>Superlinear loss via<br/>the tilted speed"]:::proved
    anglePowers["Proved · §18<br/>Two-sided power bounds on<br/>the loss and angular width"]:::proved
    lowerTail["Proved · §18<br/>Simultaneous lower bound<br/>for accessible endpoints"]:::proved
    selectionCost["Proved · §17<br/>Block deletion by minimizing<br/>variance plus a penalty"]:::proved
    labelLoss["Proved · §17<br/>One-sided costs of replacing<br/>hidden variables by row"]:::proved
    influenceBound["Proved · §17<br/>Variance bound from label<br/>and row resampling costs"]:::proved
    centerInd["Proved · §18<br/>Centered tails with<br/>cost exponent below 1/2"]:::proved
    scoreLower["Proved · §18<br/>Variance lower bounds<br/>for both endpoint laws"]:::proved
    shiftedScore["Proved · §18<br/>Variance lower bound<br/>after averaging translations"]:::proved
    growthStep["Proved · §18<br/>Upper growth of β from<br/>resampling estimates"]:::proved
    deficitMean["Proved · §18<br/>Mean deficits from<br/>the upper growth bound"]:::proved
    barrierExp["Proved · §18<br/>Exponential moment of the<br/>integer barrier cost"]:::proved
    clockCost["Proved · §18<br/>Minimum of the maximal cost<br/>over all real time cuts"]:::proved
    scoreUpper["Proved · §18<br/>Joint exponential moment and<br/>upper moment bounds"]:::proved
    hitBound["Proved · §18<br/>Changes of translated averages<br/>from hit probabilities"]:::proved
    greedyMarks["Proved · §18<br/>Rare events along all<br/>sequences of visited cells"]:::proved
    rangeBound["Proved · §18<br/>Confinement from the<br/>cost of a path"]:::proved
    rangeMean["Proved · §18<br/>Measurable optimizer and<br/>sum of expected radii"]:::proved
    spatialBlocks["Proved · §18<br/>Blocks, spatial shifts,<br/>and boundary counts"]:::proved
    finiteLetter["Proved · §18<br/>Finite labels for confined<br/>passage scores"]:::proved
    decode["Proved · §18<br/>Conditional sampling and<br/>reconstruction of the clocks"]:::proved
    affected["Proved · §18<br/>Cost increases confined to<br/>blocks within the path radius"]:::proved
    priced["Proved · §18<br/>Variance estimate from<br/>row and block probabilities"]:::proved
    blockProb["Proved · §18<br/>Probabilities of hitting a block<br/>or meeting its boundary"]:::proved
    changes["Proved · §18<br/>Second moments of increases<br/>under row replacement"]:::proved
    retention["Proved · §18<br/>Failure probability after<br/>retaining a set of labels"]:::proved
    resampling["Proved · §18<br/>Resampling bounds for<br/>translated passage costs"]:::proved
    scales["Proved · Theorem 18.1<br/>Intrinsic scales, deficits,<br/>variances, and moments"]:::proved
    geodesics["Proved · §19<br/>Planarity, composition,<br/>and continuous geodesics"]:::proved
    coercive["Proved · §19<br/>Superlinear decay as the<br/>terminal position diverges"]:::proved
    freeTerminal["Proved · §19<br/>Flat height converges to the<br/>maximum in law and moments"]:::proved
    fieldSym["Proved · §19<br/>Translation, reflection,<br/>and time reversal in law"]:::proved
    timeCells["Proved · §19<br/>Independence of observations<br/>on disjoint time intervals"]:::proved
    conditionClocks["Proved · §§27, 30<br/>Increasing conditional sample<br/>on selected clock tiles"]:::proved
    orderCouple["Proved · §§27, 30<br/>Coupling countably many<br/>ordered observations"]:::proved
    witnessData["Proved · §30<br/>Label separation and<br/>four row prescriptions"]:::proved
    rowCross["Proved · §30<br/>Forced crossings and<br/>wrong-label penalty"]:::proved
    rowConfinement["Proved · §30<br/>Confinement after<br/>a four-row change"]:::proved
    rowFillings["Proved · §30<br/>Matching probability for<br/>fillings passing the tests"]:::proved
    rowMatch["Proved · Proposition 30.3<br/>Uniform matching for<br/>dyadic windows"]:::proved
    localTrials["Proved · §§27–30<br/>Paired trials from local changes,<br/>matching, and mass bounds"]:::proved
    far["Proved · §20<br/>Score deficit for speeds above 0.99"]:::proved
    meanCost["Proved · §18<br/>Mean cost lower bound and<br/>convexity after correction"]:::proved
    local["Proved · §20<br/>Local passage estimate from<br/>scales and centered tails"]:::proved
    excursion["Proved · §39<br/>Excursion tails for all paths"]:::proved
    reversal["Proved · §19<br/>Reversal of score matrices<br/>on countable interval families"]:::proved
    intervals["Proved · §19<br/>Clock histories with independent<br/>increments on real intervals"]:::proved
    joint["Proved · §20<br/>Two-sided stationary slopes<br/>and independent future clocks"]:::proved
    stationaryH["Proved · §20<br/>Centered stationary height,<br/>variational formula, and maximizers"]:::proved
    bridges["Proved · §18<br/>Central mean estimate from<br/>fixed-duration bridges"]:::proved
    twoPanel["Proved · §18<br/>Relative error of the mean<br/>using the same bridges"]:::proved
    firstMoment["Proved · §20<br/>Stationary first moments<br/>from local passage estimates"]:::proved
    cutGap["Proved · §20<br/>Optimizer displacement<br/>from the scale estimates"]:::proved
    escape["Proved · §20<br/>Tail bound for all<br/>maximizing starting sites"]:::proved
    increments["Proved · §20<br/>Stationary moments<br/>in space and time"]:::proved
    coding["Proved · §21<br/>Coupling flat and<br/>stationary gradients"]:::proved
    mixing["Proved · Theorem 21.1<br/>Spatial mixing for<br/>interpolated heights"]:::proved
    tightProfile["Proved · §20<br/>Profile and field limits,<br/>stationary increments"]:::proved
    endpoint["Proved · §21<br/>Covariance decay for<br/>endpoint tests"]:::proved
    flatMotion["Proved · §32<br/>Free displacement and<br/>flat height oscillation"]:::proved
    flatTransfer["Proved · §32<br/>Flat and stationary profiles<br/>on expanding windows"]:::proved
    shapeAll["Proved · §19<br/>Simultaneous shape bounds<br/>at countably many times"]:::proved
    perturb["Proved · §19<br/>Motion and endpoint perturbation<br/>on countable time sets"]:::proved
    localizeAll["Proved · §19<br/>Localization at<br/>countably many cuts"]:::proved
    gridField["Proved · §19<br/>Continuous interpolation and<br/>increment bound on each cell"]:::proved
    endpointMotion["Proved · §19<br/>Motion at a fixed cut and<br/>two-endpoint tail estimates"]:::proved
    fieldTight["Proved · §19<br/>Tightness at the pressure<br/>scale from centered tails"]:::proved
    holderMoments["Proved · §19<br/>Compact supremum moments<br/>before and after taking limits"]:::proved
    fieldLimit["Proved · Theorem 19.4<br/>Passage fields at the<br/>interpolated scales"]:::proved
    slabsLaw["Proved · §19<br/>Independence of disjoint<br/>time slabs in the limit"]:::proved
    pinLower["Proved · §20<br/>First absolute moment of a<br/>stationary increment from below"]:::proved
    contShape["Proved · §20<br/>Continuous limiting cost<br/>and shape estimate"]:::proved
    fields["Proved · Proposition 20.2<br/>Invariance of the profile<br/>under the limiting field"]:::proved
    disjointClock["Proved · §27<br/>Disjoint occurrence for<br/>Poisson count arrays"]:::proved
    disjointPaths["Proved · §27<br/>Product bound for<br/>separated paths"]:::proved
    bandTail["Proved · §27<br/>Exponential bound on excess<br/>over a time interval"]:::proved
    bandTest["Proved · §27<br/>Threshold selection and<br/>a local conditioning test"]:::proved
    commonRing["Proved · §27<br/>A shared ring for paths<br/>in overlapping intervals"]:::proved
    forceLoop["Proved · §30<br/>Local loop gain and<br/>density bound"]:::proved
    harris["Proved · §22<br/>Poisson association and<br/>comparison after path exposure"]:::proved
    insertion["Proved · §26<br/>Poisson insertion and<br/>integrated generator identity"]:::proved
    merger["Proved · §26<br/>First merger for a priced list<br/>and a singleton"]:::proved
    priceChange["Proved · §26<br/>Second-moment response<br/>integrated over prices"]:::proved
    near["Proved · §26<br/>Ordering of maximizing prefixes<br/>and truncation of weights"]:::proved
    localWeights["Proved · §26<br/>Local determination of truncated<br/>weights under confinement"]:::proved
    clipping["Proved · §26<br/>Integrated truncation error<br/>and sum at a fixed cut"]:::proved
    early["Proved · §27<br/>Displacement at early cuts<br/>and integrated early mass"]:::proved
    bins["Proved · §30<br/>Independent count arrays and<br/>clock reconstruction"]:::proved
    opportunity["Proved · §§28–30<br/>Row frequencies and<br/>exceptional mass bounds"]:::proved
    paired["Proved · §30<br/>Swaps and paired trials under<br/>a bound on exceptional mass"]:::proved
    selection["Proved · §30<br/>Selection and cancellation<br/>under a bounded change of law"]:::proved
    panelAvoid["Proved · §23<br/>Exponential bound on avoiding<br/>a path on selected panels"]:::proved
    usable["Proved · §23<br/>Bounded displacement and<br/>saving on half the panels"]:::proved
    probe["Proved · §23<br/>Covariance bound for<br/>local score increases"]:::proved
    coarseGain["Proved · §27<br/>Score, retention, and packing<br/>after local changes"]:::proved
    coarseMoment["Proved · §27<br/>Conditional moments<br/>and projection of counts"]:::proved
    annulusTests["Proved · §27<br/>Detection of disjoint paths<br/>on good scales"]:::proved
    momentCharge["Proved · §27<br/>Second moment of T_N and<br/>weighted exceptional events"]:::proved
    shellRange["Proved · §28<br/>Path confinement and<br/>short-duration estimates"]:::proved
    shellBounds["Proved · §28<br/>Passage estimates over<br/>bounded dyadic windows"]:::proved
    shellControl["Proved · §28<br/>Bounds uniform under<br/>the shell swaps"]:::proved
    shellLocal["Proved · §28<br/>Local estimates and motion<br/>under the shell tests"]:::proved
    shellInitial["Proved · §28<br/>Initial bound on the<br/>range of a trajectory"]:::proved
    shellGlobal["Proved · §28<br/>Uniform trajectory bounds<br/>under shell swaps"]:::proved
    prizeDiameter["Proved · §29<br/>Diameter for finite prize lists<br/>at one interior cut"]:::proved
    bulkDiameter["Proved · §29<br/>A common exceptional set<br/>for interior cuts"]:::proved
    cappedBK["Proved · §29<br/>Disjoint occurrence under<br/>a decreasing score constraint"]:::proved
    bulkOptions["Proved · §29<br/>Weighted control of close<br/>options at interior cuts"]:::proved
    stripPaths["Proved · §29<br/>Disjoint paths and near<br/>maxima in separated strips"]:::proved
    cylinder["Proved · §29<br/>Meeting in a fixed cylinder<br/>with endpoint prices"]:::proved
    oneSystem["Proved · §29<br/>Confinement after changing<br/>one path segment"]:::proved
    nestGrid["Proved · §29<br/>Packing and second moments<br/>on the grid of cylinders"]:::proved
    nestSlice["Proved · §29<br/>Conditional failure bound<br/>on an absolute interval"]:::proved
    nestMesh["Proved · §29<br/>Finite tests on a<br/>dyadic mesh of intervals"]:::proved
    nestRegular["Proved · §29<br/>Regularity across scales<br/>before and after replacement"]:::proved
    nestReplace["Proved · §29<br/>Score bounds and retention<br/>of a prescribed segment"]:::proved
    nestTransport["Proved · §29<br/>Detection and persistence<br/>of a failed test"]:::proved
    nestFrequency["Proved · §29<br/>Failure frequency under<br/>conditional probability bounds"]:::proved
    nestTransfer["Proved · §29<br/>From absolute clocks to<br/>weighted failure estimates"]:::proved
    nested["Proved · §29<br/>Rare failed meetings on<br/>many nested scales"]:::proved
    localGeometry["Proved · §29<br/>Geometric estimates for<br/>the original and changed rows"]:::proved
    lateMeeting["Proved · §27<br/>Polynomial decay of expected<br/>late encounter mass"]:::proved
    rowChoice["Proved · §30<br/>One randomized change<br/>for four rows on two inputs"]:::proved
    shortRows["Proved · §30<br/>A common choice of boxes<br/>for short rows"]:::proved
    annuli["Proved · §27<br/>Frequency of good scales<br/>at a fixed center"]:::proved
    delayGain["Proved · §25<br/>Gain and cost of inserting<br/>two extra rings"]:::proved
    positive["Proved · §25<br/>Stationary variance<br/>at least c m / log² m"]:::proved
    exchange["Proved · §§22–30<br/>Local exchange from<br/>multiscale meeting"]:::proved
    meanTest["Proved · §32<br/>Conditional mean from mixed<br/>price correlations"]:::proved
    variation["Proved · §31<br/>Covariance and quadratic variation<br/>from the conditional mean"]:::proved
    gaussianProfile["Proved · §31<br/>Gaussian law of each<br/>stationary profile limit"]:::proved
    varianceRate["Proved · §32<br/>Variance rate V∗ ≥ 0<br/>from flat second moments"]:::proved
    brownian["Proved · §§31–32<br/>Brownian spatial law<br/>and positive rate V∗"]:::proved
    driftBound["Proved · §33<br/>Localization and moment bounds<br/>for Lipschitz drifts"]:::proved
    driftChange["Proved · §33<br/>Cameron–Martin formula<br/>on an interval"]:::proved
    driftTime["Proved · Lemma 33.3<br/>Brownian invariance under drift<br/>and additivity of the current"]:::proved
    quadraticCost["Proved · Lemma 33.4<br/>Current p²/4 and cost x²<br/>for Brownian profile limits"]:::proved
    normalizeLaw["Proved · §33<br/>Normalization to Brownian<br/>variance two"]:::proved
    driftCubic["Proved · §33<br/>Cubic bound on height scale<br/>from additive current"]:::proved


    matrix["Proved<br/>GOE matrix model and<br/>uniqueness of any edge limit"]:::proved
    sampling["Proved<br/>Gaussian entries and<br/>largest eigenvalue scaling"]:::proved
    airySeries["Proved<br/>Airy ODE and equality of<br/>the determinant series"]:::proved
    edge["Proved · PaperLib<br/>GOE matrix convergence<br/>to the Fredholm distribution"]:::proved
    fredholm["Proved · Le Chen<br/>Order-one Fredholm<br/>right-tail asymptotic"]:::proved
    tail["Proved · §37<br/>Log tail coefficient −2/3<br/>for the Fredholm formula"]:::proved
    matrixBridge["Proved<br/>Weak GOE limit, moments,<br/>and positive variance"]:::proved
    localCopies["Proved · §33<br/>Coupling of outputs on<br/>separated intervals"]:::proved
    jumpCycle["Proved · §35<br/>Three clipped jump averages<br/>and their product bound"]:::proved
    cellLaw["Proved · §34<br/>Exponential layer law<br/>with reverse weights"]:::proved
    adjoint["Proved · §34<br/>Discrete adjoint and<br/>joint reversal at a pin"]:::proved
    refMean["Proved · §34<br/>Exact means and<br/>scaled current limit"]:::proved
    refInput["Proved · §34<br/>Brownian input via<br/>exponential times"]:::proved
    refKernels["Proved · §34<br/>Point-to-point formula and<br/>comparison with tilted inputs"]:::proved
    tiltRate["Proved · §34<br/>Stationary height bounds<br/>at shifted rates"]:::proved
    firstCross["Proved · §34<br/>Uniform walk bounds<br/>by first crossing"]:::proved
    refStart["Proved · §34<br/>Side of the maximizing start<br/>at a shifted rate"]:::proved
    refPoint["Proved · §34<br/>Two-sided point bounds<br/>at the cube-root scale"]:::proved
    refMovement["Proved · §34<br/>Spatial and temporal<br/>increments at both ends"]:::proved
    refTight["Proved · §34<br/>Tightness of the interpolated<br/>exponential fields"]:::proved
    refInterval["Proved · §34<br/>Uniform lattice estimates<br/>on an output interval"]:::proved
    refShape["Proved · §34<br/>Quadratic shape of the<br/>limiting exponential field"]:::proved
    refSupport["Proved · §34<br/>Crossing, superadditivity,<br/>and compact moments"]:::proved
    refField["Proved · §34<br/>Symmetries and independent<br/>increments on disjoint slabs"]:::proved
    refChain["Proved · §34<br/>Additivity of bounded<br/>limits of lattice paths"]:::proved
    refGeo["Proved · §34<br/>Geodesics and<br/>metric composition"]:::proved
    refDecay["Proved · §34<br/>Uniform quadratic decay<br/>from field and shape bounds"]:::proved
    vertical["Proved · §34<br/>Independent exponential<br/>increments along a column"]:::proved
    rains["Proved · §34<br/>Exponential moment identity<br/>for two initial rates"]:::proved
    mgfUpper["Proved · §34<br/>Uniform stationary<br/>exponential moment bound"]:::proved
    refApprox["Proved · §34<br/>Convergence of coupled<br/>kernels along a subsequence"]:::proved
    refJoint["Proved · §34<br/>Joint profile convergence<br/>and reversal in law"]:::proved
    refCurrent["Proved · §34<br/>Bounds for Lipschitz drifts<br/>and mean current tp²/4"]:::proved
    refFlat["Proved · §34<br/>Transfer of the flat limit<br/>at all durations"]:::proved
    refPaths["Proved · §34<br/>Planarity and the reversed<br/>maximum formula"]:::proved
    diagonalPrefix["Proved · §34<br/>First large displacement<br/>of a high-scoring path"]:::proved
    refDiagonal["Proved · §34<br/>Confinement of a<br/>diagonal optimizer"]:::proved
    refWindows["Proved · §34<br/>Independent copies on<br/>separated windows"]:::proved
    refLimit["Proved · §34<br/>Reference law from the<br/>flat exponential limit"]:::proved
    modulus["Proved · §34<br/>Endpoint modulus from<br/>quadratic shape bounds"]:::proved
    triangle["Proved · §34<br/>Flat exponential CDF as<br/>a triangular integral"]:::proved
    rsk["Proved · §34<br/>Volume and weight identity<br/>for tropical RSK"]:::proved
    interlace["Proved · §34<br/>Two interlacing arrays<br/>with a common row"]:::proved
    laguerre["Proved · §34<br/>Laguerre polynomials,<br/>orthogonality, and convolution"]:::proved
    rowDet["Proved · §34<br/>Determinant for the integral<br/>over one array"]:::proved
    gram["Proved · §34<br/>Gram determinant of reflected<br/>Laguerre functions"]:::proved
    stepDet["Proved · §34<br/>Fredholm determinant<br/>of a step kernel"]:::proved
    lagEdge["Proved · §34<br/>Pointwise kernel limit and<br/>uniform exponential bound"]:::proved
    airy["Proved · §34<br/>Convergence of the integral<br/>to the Airy determinant"]:::proved
    jumpTransform["Proved · §35<br/>Cubic term in the clipped<br/>jump and gap transforms"]:::proved
    compositionLaw["Proved · §36<br/>Composition of independent<br/>layers in law"]:::proved
    gapMoments["Proved · §35<br/>Clipped gap moments against<br/>bounded output tests"]:::proved
    gapLaw["Proved · Proposition 35.2<br/>Comparison across a gap<br/>in total variation"]:::proved
    telescope["Proved · §36<br/>Zero-sum tests from the<br/>averaged comparison"]:::proved
    slide["Proved · §35<br/>Comparison of marginals<br/>as the gap moves"]:::proved
    reflection["Proved · §35<br/>Brownian reflection<br/>and oscillation bounds"]:::proved
    gapControl["Proved · §35<br/>Profile difference bound<br/>across the moving gap"]:::proved
    twin["Proved · §36<br/>Opposite monotonicity of<br/>two near-extremum events"]:::proved
    fixedMod["Proved · §36<br/>Uniform localization and<br/>modulus for fixed slabs"]:::proved
    fixedPair["Proved · §36<br/>Truncation error at the two<br/>ends of the interpolation"]:::proved
    shiftEvent["Proved · §36<br/>Near-extremum probability<br/>averaged over the shift"]:::proved
    pairTests["Proved · §36<br/>Averaged comparison<br/>for one output height"]:::proved
    pinTests["Proved · §36<br/>Zero-sum tests determine<br/>the pinned joint law"]:::proved
    flatZero["Proved · §36<br/>From stationary pairs<br/>to flat initial data"]:::proved
    comparison["Proved · §§33–36<br/>Flat maximum and<br/>single-column law"]:::proved
    realTime["Proved · §36<br/>Real-time height convergence<br/>from field convergence"]:::proved
    standard["Proved · §§36–37<br/>Standardized GOE law and<br/>convergence of all moments"]:::proved
    laplace["Proved · §37<br/>log E exp(qξ₁) ∼ q³/3"]:::proved
    finite["Proved · Proposition 37.1<br/>Logarithmic pressure error"]:::proved
    calibration["Proved · §37<br/>GOE law at the intrinsic scale<br/>and regular variation of index 1/3"]:::proved
    gumbel["Proved · §38<br/>Gumbel perturbation identity<br/>and cubic Taylor error"]:::proved
    replace["Proved · §38<br/>Error of replacing one<br/>Gaussian increment"]:::proved
    verticalGain["Proved · §19<br/>Positive chance of a local gain<br/>in a fixed number of cells"]:::proved
    divided["Proved · §23<br/>Near maximizers confined<br/>to disjoint intervals"]:::proved
    cutDiameter["Proved · §23<br/>Diameter of near maximizers<br/>at a fixed interior cut"]:::proved
    meeting["Proved · §23<br/>Near-optimal paths from<br/>one starting site meet"]:::proved
    endProb["Proved · §32<br/>Common rightmost endpoint"]:::proved
    scalar["Proved · §§26, 30<br/>Scalar exchange from paired trials<br/>and meeting estimates"]:::proved
    steps["Proved · §32<br/>Differences of second moments<br/>for flat profiles"]:::proved
    mixed["Proved · §§32, 38<br/>Mixed price correlations"]:::proved
    blocks["Proved · §38<br/>Variance rate and block sums<br/>of squared increments"]:::proved
    prices["Proved · §38<br/>Gaussian comparison of<br/>expected maxima"]:::proved
    preserve["Proved · §39<br/>Preservation of prices from<br/>initial comparison and localization"]:::proved
    covariance["Proved · §39<br/>Covariance error rate from<br/>price and sixth moment bounds"]:::proved
    localization["Proved · §39<br/>Localization from one-site<br/>stationary moments"]:::proved
    cuts["Proved · §39<br/>Gaussian covariance limit<br/>from localization in L²"]:::proved
    doubling["Proved · §39<br/>Doubling of the Gaussian response"]:::proved
    jointLimit["Proved · §39<br/>Joint convergence of gain<br/>and endpoint increment"]:::proved
    gaussianShift["Proved · §39<br/>Finite Gaussian shift and<br/>random reachable radius"]:::proved
    tiltDerivative["Proved · §39<br/>Second derivative equals<br/>the covariance limit"]:::proved
    response["Proved · §39<br/>Response asymptotic and<br/>continuum covariance D²/2"]:::proved
    coefficient["Proved · §§39–40<br/>a³ = κ V∗² / 8<br/>Fixed units for the flat marginal"]:::proved
    target["Proved · Theorem 1.1<br/>Flat GOE limit at scale ∛t<br/>with all fixed moments"]:::goal


    clocks --> paths
    clocks --> box
    paths --> speed
    paths & box --> split
    box & speed --> freeTail
    split --> shape
    speed --> cycle
    paths --> tilt
    paths --> flow
    flow & speed --> equilibrium
    cycle & tilt & scores --> edgeGap
    freeTail --> pressure
    shape & speed --> profile
    profile & freeTail --> scores
    scores --> dual
    clocks --> trial
    clocks --> count
    dual & trial --> fast
    fast --> records
    records --> freeFast
    freeFast & count --> geometry
    clocks --> bits
    bits --> graphMean
    graphMean & differences --> mesh
    graphMean --> planar
    mesh & dual --> meshUpper
    count & edgeGap & meshUpper --> meshLower
    planar & mesh --> defect
    defect --> periods
    periods & meshLower --> fixedPrice
    bits --> influence
    influence & periods --> floor
    periods --> resize
    periods --> marks
    marks --> switch
    switch --> common
    sparse --> deletion
    switch --> light
    bands & layer --> directed
    layer --> refinement
    directed & offsets & refinement --> greedy
    light --> junction
    junction --> connect
    connect --> savings
    savings & greedy --> payment
    savings --> tests
    tests --> repeated
    repeated --> hull
    deletion & savings --> collisions
    payment & permutation & collisions --> compression
    deletion --> entropy
    entropy & compression --> signs
    hull --> realize
    realize --> lower
    lower & deletion --> projection
    projection --> debit
    debit --> length
    length --> panels
    marks & influence --> activation
    realize --> squares
    debit --> access
    squares & access & length --> misses
    access & activation --> detour
    marks --> turnsPath
    turnsPath & debit --> later
    misses & detour & later --> slow
    panels & permutation --> sheared
    signs & sheared & slow & longPrice --> trace
    length --> omitted
    length --> longPrice
    connect & deletion --> adjusted
    trace --> rareGrid
    rareGrid & adjusted --> orderedPrice
    orderedPrice --> lists
    floor & panels --> rigid
    rigid & omitted & compression --> walls
    walls --> alarms
    alarms --> clipMean
    walls --> routes
    walls --> packing
    clipMean & routes & packing --> improve
    lists --> attain
    attain --> offer
    offer --> repeatLink
    repeatLink --> twoPeriods
    geometry & resize & common & twoPeriods & improve --> direction
    separation --> uniformStrip
    uniformStrip --> product
    product --> barrierMoments
    deficitMean & anglePowers --> scales
    count --> cutProduct
    trial --> attach
    cutProduct & dual --> pressureBlocks
    attach & pressureBlocks --> fixedCells
    fixedCells & barrierMoments --> meanBound
    spread & roadBand --> contact
    meanBound --> returnCost
    returnCost --> sublinear
    sublinear & width --> edgeCost
    edgeCost --> excessCost
    excessCost --> nearEdge
    nearEdge --> angular
    profile & pressure --> width
    direction & fixedPrice --> separation
    paths --> atom
    separation & atom --> spread
    sublinear --> upperRoad
    sublinear --> lowerPanels
    lowerPanels & angular --> roadLower
    upperRoad & roadLower --> roadBand
    edgeGap --> far
    scores & width --> meanCost
    deletion --> resample
    resample & lowerTail --> slabTail
    slabTail --> centerInd
    poincare --> selectionCost
    selectionCost & labelLoss --> influenceBound
    influenceBound & hitBound --> priced
    priced & retention & changes --> resampling
    resampling & shiftedScore --> growthStep
    scoreLower & endpointMotion --> shiftedScore
    growthStep --> deficitMean
    contact --> barrierExp
    barrierExp --> clockCost
    clockCost --> scoreUpper
    labelLoss --> hitBound
    localizeAll --> rangeBound
    rangeBound & scoreUpper & greedyMarks --> rangeMean
    endpointMotion --> finiteLetter
    bins & finiteLetter --> decode
    rangeMean & spatialBlocks & decode --> affected
    affected --> blockProb
    rangeMean --> changes
    blockProb --> retention
    verticalGain --> scoreLower
    contact --> centralTail
    contact --> linearPrices
    linearPrices --> jump
    jump --> lossGrowth
    centralTail & lossGrowth --> anglePowers
    centralTail --> lowerTail
    centerInd & meanCost --> bridges
    bridges --> twoPanel
    twoPanel --> local
    clocks --> intervals
    flow & scores & intervals --> reversal
    equilibrium & intervals --> joint
    joint & reversal --> stationaryH
    stationaryH & local --> firstMoment
    lossGrowth & local & far --> cutGap
    cutGap & firstMoment --> escape
    escape --> increments
    tightProfile --> fields
    increments & deficitMean --> pinLower
    pinLower & fieldLimit --> tightProfile
    coding & pinLower --> mixing
    mixing & meanTest --> variation
    scores --> gridField
    cutGap --> endpointMotion
    endpointMotion --> shapeAll
    shapeAll --> localizeAll
    localizeAll --> perturb
    perturb & fieldTight --> geodesics
    geodesics --> coercive
    coercive & holderMoments --> freeTerminal
    freeTerminal & fieldSym & slabsLaw --> fieldLimit
    reversal & gridField --> fieldSym
    intervals --> timeCells
    timeCells --> slabsLaw
    gridField & endpointMotion --> fieldTight
    fieldTight --> holderMoments
    intervals & paths --> insertion
    insertion & scores --> merger
    insertion & scores --> priceChange
    merger & priceChange --> near
    near --> localWeights
    near & increments --> clipping
    clipping --> early
    intervals --> bins
    bins & localWeights --> paired
    paired --> opportunity
    annulusTests --> momentCharge
    meeting --> lateMeeting
    shellLocal --> shellInitial --> shellGlobal
    cutDiameter --> prizeDiameter
    prizeDiameter --> bulkDiameter
    disjointClock --> cappedBK
    lateMeeting & momentCharge & bulkDiameter --> bulkOptions
    panelAvoid & cappedBK & bandTail --> stripPaths
    stripPaths --> cylinder
    bulkOptions & shellGlobal --> oneSystem
    coarseMoment --> nestGrid
    cylinder --> nestSlice --> nestMesh
    shellGlobal --> nestRegular --> nestReplace
    nestMesh & nestReplace --> nestTransport
    nestGrid & nestTransport & nestFrequency & nestTransfer --> nested
    oneSystem & nested --> localGeometry
    bandTail --> shellControl --> shellBounds --> shellRange --> shellLocal
    coarseGain --> shortRows
    shortRows --> rowChoice
    localGeometry --> witnessData
    witnessData & rowChoice --> rowCross --> rowConfinement --> rowFillings --> rowMatch
    opportunity & rowMatch & clipping --> localTrials
    coarseMoment --> annuli --> annulusTests
    localTrials & fields & selection & early --> exchange
    orderCouple & bins --> conditionClocks
    conditionClocks & local --> forceLoop
    bins --> disjointClock
    disjointClock --> disjointPaths
    disjointPaths & forceLoop & bandTail --> bandTest
    bandTest --> commonRing
    commonRing --> coarseGain --> coarseMoment
    paths --> delayGain
    delayGain & endProb & flatTransfer --> positive
    shapeAll & disjointClock --> bandTail
    mixed & positive --> meanTest
    variation --> gaussianProfile
    gaussianProfile --> brownian
    flatTransfer & steps --> varianceRate
    matrix --> sampling
    sampling & airySeries --> edge
    cutGap --> flatMotion
    flatMotion & coding --> flatTransfer
    intervals --> harris
    harris & scales --> panelAvoid
    local --> usable
    harris --> probe
    local --> verticalGain
    usable & probe & verticalGain --> divided
    divided & flatMotion --> cutDiameter
    panelAvoid & cutDiameter --> meeting
    meeting --> endProb
    exchange & endProb --> scalar
    scalar --> steps
    varianceRate --> mixed
    fieldLimit --> contShape
    contShape & fields --> driftBound
    brownian --> driftChange
    driftChange & driftBound --> driftTime
    driftTime --> driftCubic
    driftCubic --> quadraticCost --> normalizeLaw
    cellLaw --> adjoint --> refMean
    cellLaw --> refInput --> refKernels
    cellLaw --> vertical --> rains --> mgfUpper
    mgfUpper --> tiltRate
    rains --> firstCross
    firstCross & tiltRate & refKernels --> refStart
    refStart & refPaths --> refPoint
    refPoint --> refMovement --> refTight
    refTight --> refApprox --> refSupport --> refField
    refPoint --> refInterval
    refInterval & refField --> refShape --> refDecay
    refDiagonal & refApprox --> refChain
    refChain & refDecay --> refGeo
    refMean & refGeo --> refJoint
    refKernels --> refPaths
    refPaths & mgfUpper --> diagonalPrefix
    diagonalPrefix & refInterval --> refDiagonal
    refJoint & reflection & driftBound --> refCurrent
    refDiagonal & refApprox --> refWindows
    refWindows & refCurrent --> refLimit
    normalizeLaw --> localCopies --> jumpCycle
    triangle --> rsk --> interlace --> rowDet
    laguerre --> rowDet
    rowDet --> gram --> stepDet
    laguerre --> lagEdge
    stepDet & lagEdge --> airy
    refJoint & airy --> refFlat --> refLimit
    normalizeLaw --> modulus
    jumpCycle --> jumpTransform
    normalizeLaw --> compositionLaw
    jumpTransform --> gapMoments --> gapLaw
    gapLaw & refLimit --> slide
    slide --> gapControl
    twin --> shiftEvent
    modulus --> fixedMod --> fixedPair
    fixedPair & gapControl & shiftEvent --> pairTests
    compositionLaw & pairTests --> telescope --> pinTests --> flatZero
    flatZero & matrixBridge --> comparison
    increments & localizeAll --> coding
    localization --> endpoint
    endpoint & standard --> blocks
    blocks & replace --> prices
    gumbel --> replace
    fredholm --> tail
    edge & tail --> matrixBridge
    matrixBridge --> laplace
    local & far --> finite
    fieldLimit --> realTime
    comparison & realTime & laplace & finite --> calibration
    calibration --> standard
    prices --> preserve
    local --> excursion
    excursion & jointLimit --> localization
    localization --> cuts
    cuts & preserve & covariance --> doubling
    calibration --> jointLimit
    cuts --> response
    paths --> gaussianShift --> tiltDerivative
    response & doubling & tiltDerivative --> coefficient
    paths & bins --> clockProcess
    coefficient & clockProcess --> target
    classDef proved fill:#e0f2eb,stroke:#21705a,color:#123c31,stroke-width:2px
    classDef goal fill:#183858,stroke:#183858,color:#ffffff,stroke-width:2px
```

## Additional results and the joint limit in §40

[Finite TASEP events](KPZ/Corner/Peaks/Event.lean) and [Armstrong’s finite-wedge formula](vendor/kpz-directed-landscape/KPZDirectedLandscape/KPZFixedPoint/Representation/FiniteWedgeCdf.lean) identify the output laws of the reference field.  The [comparison for Brownian input](KPZ/Transition/Endpoints.lean) transfers these laws to deposition for [each finite wedge](KPZ/Transition/Wedges.lean) and [flat input](KPZ/Transition/Flat.lean).  For [any continuous input with localized maxima](KPZ/Transition/Output.lean), approximation by finite wedges gives equality of the two output laws.  A [separation estimate](KPZ/JointLaw/Theorem.lean) permits the [exchange of short time intervals](KPZ/Exchange/Theorem.lean) for several tilted inputs on the same field.  Their joint output laws [determine the field law](KPZ/Reconstruction/Theorem.lean), so [every deposition limit agrees with the exponential reference](KPZ/Landscape/Unique.lean).

```mermaid
flowchart TD
    depositionRow["Proved · §40<br/>Point-source and exponential profiles<br/>have the same limit"]:::proved
    lastCell["Proved · Exponential weights<br/>Last-cell equation"]:::proved
    particleRate["Proved · Packed TASEP<br/>Particle equation"]:::proved
    positionPassage["Proved · Finite sets of targets<br/>Equality of event probabilities"]:::proved
    expScaling["Proved · Exponential passage times<br/>Moving endpoints"]:::proved
    wedgeCdf["Proved · One-wedge Fredholm law<br/>for the limiting profile"]:::proved
    airyTwo["Proved · §40<br/>Point-source Airy₂ limit"]:::goal
    several["Proved · Exponential weights<br/>Several starting peaks and targets"]:::proved
    referenceDL["Proved · Reference field<br/>Independent increments, composition,<br/>and all finite-wedge distributions"]:::proved
    vector["Proved · Joint law of a Brownian<br/>input and the output profile"]:::proved
    allWedges["Proved · Deposition limits<br/>All finite-wedge distributions"]:::proved
    flatTransition["Proved · Equality in law<br/>of the flat output profiles"]:::proved
    flatProfile["Proved · Local uniform convergence<br/>of the flat height profile"]:::proved
    profilesJoint["Proved · Joint subsequential limits<br/>Field, flat profile, and point source"]:::proved
    slopeUnique["Proved · Stationary profile<br/>at one slope is Brownian with drift"]:::proved
    queue["Proved · Invariant pair on the lattice<br/>and convergence of the maxima"]:::proved
    horizon["Proved · Joint stationarity<br/>at two slopes"]:::proved
    triple["Proved · Survival bound<br/>for three Brownian paths"]:::proved
    bracket["Proved · Bounds on increments<br/>by tilted stationary profiles"]:::proved
    branch["Proved · Separation estimate<br/>for two starting profiles"]:::proved
    hitGrid["Proved · First hits on dense grids<br/>Reflection and decay"]:::proved
    airyConvolution["Proved · Reflected Airy convolution<br/>and height integral"]:::proved
    flatSeries["Proved · Airy₁ Fredholm series<br/>Dilation and convergence"]:::proved
    flatGrid["Proved · Finite wedges approximate<br/>the flat event"]:::proved
    airyOne["Proved · Flat Airy₁ law"]:::goal
    generalInput["Proved · Transition laws<br/>for continuous inputs with localized maxima"]:::proved
    insert["Proved · Exchange of short intervals<br/>for several tilted inputs"]:::proved
    endpoints["Proved · Limits at both ends<br/>of the exchange interval"]:::proved
    reconstruct["Proved · Recovery of the field<br/>from coupled tilted inputs"]:::proved
    uniqueDL["Proved · Uniqueness of the joint law<br/>among subsequential limits"]:::proved
    fieldDL["Proved · Joint directed-landscape limit<br/>at integer scales"]:::proved
    coneTail["Proved · §17<br/>Gaussian bound for<br/>interior passage scores"]:::proved
    speedControl["Proved · Lemma 17.2<br/>Exclusion of high speeds<br/>on polynomial scales"]:::proved
    baseline["Proved · Lemma 17.3<br/>Centered passage moments<br/>bounded by Cp√t"]:::proved
    boxBounds["Proved · Lemma 17.5<br/>Simultaneous box estimates"]:::proved
    boxContinuity["Proved · Proposition 17.6<br/>Oscillation on compact sets"]:::proved
    delayUniform["Proved · Theorem 25.1<br/>Variance increments<br/>for all T ≥ Kn and at equilibrium"]:::proved
    unpinned["Proved · §34<br/>Unpinned Brownian measure<br/>and the L² adjoint"]:::proved
    reverseJump["Proved · §35<br/>Signed current identity<br/>for the reverse transition"]:::proved
    gridBarrier["Proved · §17<br/>Exponential barrier tail<br/>for all k ≥ 1 on the grid"]:::proved
    realBarrier["Proved · Lemma 17.4<br/>Real durations, all time cuts,<br/>and attainment of the minimum"]:::proved
    endpointPressure["Proved · Proposition 17.1<br/>Joint exponential moment<br/>for varying endpoints"]:::proved
    slabGraph["Proved · Proposition 17.7<br/>Slab moments and vanishing<br/>variance per slab"]:::proved
    stripMoments["Proved · Lemma 18.2<br/>All finite moments in vertical strips<br/>for any positive exponent"]:::proved
    envelopeBoxes["Proved · Lemma 18.3<br/>Exponential moments of the<br/>continuum box supremum"]:::proved
    timeDelay["Proved · Lemma 18.4<br/>Longer duration with<br/>an O(log² N) error"]:::proved
    strongTail["Proved · §18.9<br/>Centered tails for every<br/>exponent between ¼ and ½"]:::proved
    envelopeMarks["Proved · Lemma 18.9<br/>All real moment orders p ≥ 2<br/>and one mark per starting bin"]:::proved
    sharpMean["Proved · Lemma 19.1<br/>Mean error in any interior cone<br/>at every real duration t ≥ 1"]:::proved
    selectedPaths["Proved · §14<br/>Selected paths with<br/>an integrable defect bound"]:::proved
    symmetricMenu["Proved · §14<br/>Finite dyadic levels for the<br/>symmetric cutoff of Sharp.mean"]:::proved
    envelopeMotion["Proved · Proposition 19.2 and Lemmas 19.3, 19.5<br/>Interpolated units and both<br/>excess-cost thresholds"]:::proved
    realShape["Proved · Proposition 19.2<br/>Fixed intervals and all pairs<br/>in a slab, in pressure units"]:::proved
    realMotion["Proved · §§19.3 and 19.5<br/>Localization and motion at all cuts<br/>for excess at most β"]:::proved
    confinedReturn["Proved · Proposition 18.5<br/>Envelope growth and a<br/>confined return at time s"]:::proved
    referenceBounds["Proved · Lemma 34.1<br/>Both transitions for each<br/>subsequential reference limit"]:::proved
    gapMovement["Proved · Proposition 35.2 and Lemma 35.3<br/>Gap movement on polynomial intervals<br/>for every conditional input kernel"]:::proved
    operatorEquality["Proved · Proposition 36.1<br/>Equal L² operators for arbitrary<br/>subsequential limits"]:::proved
    interpolated["Proved · §18<br/>Envelope comparison<br/>at real durations"]:::proved
    localForcing["Proved · Lemma 19.7<br/>Favorable and unfavorable<br/>intervals at every center"]:::proved
    currentDerivatives["Proved · §34<br/>Derivatives of current moments<br/>and cutoff errors in both directions"]:::proved
    observedPaths["Proved · Lemma 22.1<br/>Conditional comparison given the<br/>optimizer and its encountered rings"]:::proved
    testTransfer["Proved · Proposition 20.3<br/>Separation test and<br/>Brownian subsequential limits"]:::proved
    testCriterion["Proved · Proposition 31.1<br/>Equivalent mean, separation,<br/>and spatial martingale tests"]:::proved
    threeCycle["Proved · §35<br/>Three jumps and the<br/>exponential change of law"]:::proved
    realJump["Proved · §35<br/>Exact current transform<br/>at real slopes"]:::proved
    formalJump["Proved · Lemma 35.1<br/>Jump identity through<br/>each finite Taylor order"]:::proved
    units["Proved · §§39–40<br/>Fixed height and spatial scales"]:::proved
    stationaryLimit["Proved · Theorem 32.1<br/>Brownian limit with mixed moments<br/>π cₘ² / (2m) → V∗"]:::proved
    regularLoss["Proved · Theorem 33.1<br/>d(z) / z² → χ<br/>a³ = V∗² / (16χ)"]:::proved
    reachCompact["Proved · Compact sets<br/>Simultaneous reachability<br/>with probability tending to one"]:::proved
    realDL["Proved · Real scales<br/>Monotonicity and interpolation"]:::proved
    jointDL["Proved · Theorem 40.1 and corollary<br/>Joint limit and both Airy laws<br/>in intrinsic and fixed units"]:::goal
    lastCell & particleRate --> positionPassage
    positionPassage & expScaling --> wedgeCdf
    depositionRow & wedgeCdf --> airyTwo
    lastCell & particleRate & expScaling --> several
    several --> referenceDL
    referenceDL & vector --> allWedges
    vector --> flatTransition --> flatProfile
    hitGrid --> airyConvolution
    referenceDL & hitGrid --> flatGrid
    flatGrid & airyConvolution & flatSeries --> airyOne
    flatProfile & depositionRow & allWedges --> profilesJoint
    slopeUnique & queue --> horizon
    horizon & triple & bracket --> branch
    allWedges --> generalInput
    branch & generalInput --> insert
    insert & endpoints & reconstruct --> uniqueDL
    profilesJoint & uniqueDL --> fieldDL --> realDL
    coneTail --> speedControl --> baseline
    realBarrier & endpointPressure --> boxBounds --> boxContinuity
    jointDL --> unpinned
    realJump & unpinned --> reverseJump
    coneTail --> gridBarrier
    gridBarrier --> realBarrier
    gridBarrier --> endpointPressure
    boxBounds & units --> slabGraph
    realBarrier --> stripMoments
    boxBounds & interpolated --> envelopeBoxes
    regularLoss & confinedReturn & fieldDL --> timeDelay
    selectedPaths --> symmetricMenu
    units & realShape & realMotion & interpolated --> envelopeMotion
    baseline --> realShape --> realMotion
    units & baseline --> strongTail
    strongTail & envelopeBoxes & slabGraph --> envelopeMarks
    realShape & strongTail --> sharpMean
    interpolated --> localForcing --> confinedReturn
    referenceDL & unpinned & currentDerivatives --> referenceBounds
    referenceBounds --> gapMovement
    referenceBounds & generalInput --> operatorEquality
    jointDL --> currentDerivatives
    realShape --> observedPaths
    testTransfer --> testCriterion
    threeCycle & jointDL --> realJump --> formalJump
    units & delayUniform --> stationaryLimit --> regularLoss
    units --> regularLoss
    units --> reachCompact
    units & realDL & airyOne & airyTwo --> jointDL
    classDef proved fill:#e0f2eb,stroke:#21705a,color:#123c31,stroke-width:2px
    classDef goal fill:#183858,stroke:#183858,color:#ffffff,stroke-width:2px
```

## Build

Theorem 1.1 and the right-continuous clock model use these targets.

```sh
lake exe cache get
lake build KPZ.Theorem KPZ.ClockPath.General
lake env leanchecker --fresh KPZ.ClockPath.General
```

Theorem 1.1 uses the first row of Proposition 3.1.  The second row has a separate target, `lake build KPZ.Folded.Fourteen`.

The full build includes §40.  The [audit](Audit.lean) checks axiom dependencies.  [Replay](Replay.lean) rechecks selected proofs and their dependencies in an empty Lean kernel.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```
