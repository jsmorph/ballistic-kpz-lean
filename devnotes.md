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
- [x] Prove the fixed-scale deduction and identify the remaining probabilistic estimates.
- [x] Prove existence of the pressure and its inverse scale.
- [x] Bound the pressure by a quadratic near zero.
- [x] Prove shape separation and polynomial variance growth.
- [x] Prove lower power growth of β and angular contraction.
- [x] Prove superlinear loss and the two angular bounds.
- [x] Bound the upper growth exponent of β away from 1/2.
- [x] Derive tightness, compact supremum moments, and the single-site meeting estimate from scale and tail estimates.
- [x] Prove centered tails and both variance lower bounds.
- [x] Establish Proposition 20.1 and the geometry of subsequential limits.
- [x] Prove the GOE matrix identification.
- [x] Prove multiscale meeting and apply the reduction to Theorem 1.1.

Section 3 cites two verification programs.  Neither file appears in the source revision.  The text specifies the state update and the integer recursion.

## Clock law

For a duration `t` and a finite set of sites `B`, a particular ordered list of `n` rings has mass `exp (-|B| t) t^n / n!`.  This records the order needed by the height update.  The proof of `restrict_historyLaw` sums over all interleavings with the deleted sites.  [Mathlib’s Kolmogorov extension theorem](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/MeasureTheory/Constructions/KolmogorovExtension.lean) then gives a probability law on compatible lists.  `join_clocks` proves the concatenation identity for independent intervals.  The construction gives the one-time marginals needed for Theorem 1.1.

For disjoint sets of sites, the two operators that append one ring on their respective sets commute.  The binomial theorem counts the interleavings of the two histories.  The factorial in the Poisson weight cancels the binomial coefficient, giving a product law.  Induction over finite families gives `clocks_iIndep`.

The exponential weight of a path of maximal depth after a ring at the current site is at most the sum of the three continuation weights times the weight for one decision.  Summing over all histories gives `depthExp_bound`.  Markov’s inequality at exponent one gives `word_bound` with constant `3e`.

## Speed

Independent continuation gives superadditivity of the mean.  Splitting time into blocks of length `s` and a remainder proves convergence to the supremum of the mean rates.  The proof of the law of large numbers uses the expected squared positive part of the deficit from a deterministic level.  Adding a block and increasing that level by the mean score of the block increases this expectation by at most the second moment of the block score.  The normalized error tends to zero by choosing a block with mean rate close to the supremum.

## Passage times

The [remaining-time proof in §2](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L232-L275) works for a target preserved under insertion of rings.  In a finite box of size `N`, the recursion charges `1/N` for one step before the hit and averages the remaining costs over sites.  A prescribed word that hits the target bounds all truncations.  Integrating each Poisson weight in time gives `1/N^(n+1)` for a word of length `n`.  Summing over missed words identifies the limiting cost with the integral of the survival probability.

If the next ring at site `i` reduces the cost by `dᵢ`, the reductions are nonnegative and sum to one before the hit.  Convexity gives `exp(z dᵢ) ≤ 1 + (exp z − 1)dᵢ`.  Summing over words gives the exponent `t(exp z − 1) − z μ` for hitting by time `t` when `z ≥ 0` and for missing by time `t` when `z ≤ 0`, where `μ` is the initial cost.  The one-sided bounds at distance `u` from the mean are `exp(−u²/(4(μ+u)))`.

- [x] Prove the finite-box estimates.
- [x] Pass to the infinite system and compare the mean at different displacements.
- [x] Bound the free score above its speed.
- [x] Prove the horizontal mean and the doubling estimate.
- [x] Prove Theorem 2.1, including both inequalities for the mean and the probability bound.
- [x] Complete the bounds on scores in Corollary 2.2.

The survival probability decreases as the box grows.  Any box containing one successful word gives an integrable bound.  Dominated convergence gives the infinite-volume mean, and the two tail bounds pass to the limit.

For subadditivity, let `F(r)` be the expected time still needed to reach the final target after history `r`.  The sum of its decreases over a finite set of sites is at most one.  Before the intermediate target is reached, the finite-box cost `b` of reaching it has total decrease one.  For any positive `ε`, the bounded difference `F − (1+ε)b` therefore has a strictly positive average increase before the intermediate target.  Its supremum can be approached on the target, where translating the second path bounds the remaining time.  Taking the limit over boxes proves subadditivity.

Subadditivity for the free target gives an upper bound on the mean time to reach `nk`.  At time `n(μ + ε)`, with `μ` the mean for level `k`, the late bound gives an exponentially small probability of missing level `nk`.  The speed bound on the expected score then yields `k ≤ vμ`.  The early bound gives the free upper tail.

## Doubling the target

The [curve split in §2](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L291-L341) has an exact discrete form.  A decision word of displacement `2x` and score at least `2k` splits into a prefix and a suffix with at least `k` stays each.  Move a window from that prefix to that suffix.  A jump can cross either boundary alone.  Two stays can cross the two boundaries together.  Each move preserves at least `k` stays inside and outside, and changes the displacement by at most one.  The starting and ending displacements sum to `2x`, so some window has displacement `x`.

In a box of size `N`, use a uniformly sampled word with `NT` rings.  The exponential bounds apply to each window of `Nm` rings with time parameter `m`.  Each of the three pieces from the split lies inside such a window with endpoints at multiples of `N`, increasing its duration by at most two.  The union bound over windows, starting sites, displacements, and scores gives a history satisfying all the tests.  The result is `μ(x,k) ≤ μ(2x,2k)/2 + 520√(r log(2r))`.

[Fekete’s lemma](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Subadditive.lean) gives a limiting shape along each ray after rounding to the lattice and adding four to absorb the rounding error.  Lipschitz continuity of the mean makes the limit independent of the approximating sequence.  For `r ≥ 2`, doubling the target multiplies `√(r log(2r))` by at most `7/4`.  Thus the normalized errors sum to at most eight times the first error.

For a fixed target, any path that first succeeds during a new interval uses a last ring at the target or one of its neighbors.  This gives a Lipschitz bound of three on the arrival probability for nonnegative times.  Its extension by zero to negative times defines the [Stieltjes measure](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/MeasureTheory/Measure/Stieltjes.lean) `hittingLaw`.  Theorem 2.1 uses this marginal law.  Its expectation equals the integral of the survival probability.

## Fixed-time scores

The law of large numbers identifies the speed in [Corollary 2.2](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L343-L391).  If `b f(0,1) > 1`, the early bound for level `⌈bt⌉` decays exponentially at every site.  The depth bound restricts the endpoints to an interval of length proportional to time with exponentially small error.  Thus `M_t / t` exceeds `b` with probability tending to zero, which proves `v ≤ 1/f(0,1)`.  The reverse bound follows from the mean free passage time.

For fixed displacement `x`, subadditivity and homogeneity give the chord inequality `b(f(x,a) − |x|) ≤ a(f(x,b) − |x|)` for `0 ≤ a ≤ b`.  Taking one of the levels to be `t g(x/t)` converts errors in score to errors in time.

The score `passageScore i j ω` takes values in the natural numbers with an extra bottom element for an unreachable endpoint.  Under the almost-sure depth bound, comparison with an integer level is equivalent to arrival of the corresponding target.  The two rounded levels at each site have failure probability at most `2 t^{−(A+1)}` for large times.  The union bound costs at most `3t`.  At the origin the lower estimate with `A = 1` bounds the loss in the mean due to the exceptional event by a constant.

## Cycle comparison

For the [finite computation in §3](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L394-L461), each residue has a representative on the line.  The payoff is the maximum over retained representatives of the future seed score at the site minus the gap, truncated at zero.  If the representatives see one ring during the first interval, a path can stay or change its residue by one.  The initial payoff therefore dominates the gain plus the updated payoff on the remaining interval.  If there are zero or several rings, insertion of rings preserves the original payoff on that interval.

The probability of exactly one ring at a specified representative and none at the others in an interval of duration δ is `δ exp(−Wδ)`.  Induction on the number of intervals proves `n δ exp(−Wδ) L ≤ cap + Q E M_{nδ}` for every valid drift bound `L` with potential at most `cap`.  First sending `n` to infinity, then δ to zero, gives `L ≤ Qv`.

Lean generates the 2,273 rows at elaboration.  The kernel checks the initial state, each transition up to a cycle symmetry, and the integer inequality in every row.  The generator computes the potential after 99 iterations.  The proof uses the largest potential among all rows representing a given state.  The resulting bound `v ≥ 1.951157` suffices for §§4 and 7.

### Second row of Proposition 3.1

At width 14 and cutoff 4, the [generator](KPZ/Folded/GenerateFourteen.lean) enumerates 511,958 states up to rotation and reflection.  Each step of the potential recursion uses integer division by 14.  I checked the recurrence with an independent C++ calculation that updates each site individually.  The two implementations agree on all 31,741,396 bytes of state, potential, and edge data.  The [drift proof](KPZ/Folded/Verify.lean) accepts any table satisfying the checks, regardless of its origin.

A [packed state](KPZ/Folded/Packed.lean) contains a potential, the 14 gaps, the gaps raised by one and capped at five, and the reversed gaps.  [Rotation](KPZ/Folded/Rotations.lean) places the ringing site at digit one in base eight.  The [update](KPZ/Folded/Advance.lean) changes the three low digits.  The other eleven digits agree with either the original or the raised word.  A transition records a row index and one of 28 orientations.  The kernel checks the gap bounds, the two auxiliary words, the oriented target of every transition, and the drift inequality.

- [x] Prove that passing the row checks suffices for drift at least 2,004,877 at denominator one million.
- [x] Compare the Lean and C++ tables.
- [x] Check all 511,958 rows in the kernel and derive the speed bound.

[The second row](KPZ/Folded/Fourteen.lean) proves $2.004877\le v$.  The [table](KPZ/Folded/Data.lean) took 354 seconds to generate in Lean.  Checking all 7,167,412 transitions with `decide +kernel` took another 44 minutes 27 seconds across four cores on spark2.  The drift and speed theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.  The default build proves the first row, which suffices for the edge gap.

## Tilted path comparisons

For slope one, write `F(r,x)` for the best score plus endpoint from site `x` through the remaining rings `r`.  The invariant in [§4](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L463-L624) has a backward formulation.  For each active offset `j` the comparison bound `a(j)` satisfies `F(r,x) ≥ a(j) + F(r,x+j)`.  At a ring of the current site, choose a maximizing move with ties resolved in the order stay, right, left.  This move survives and preserves the invariant.  At all other rings, the update preserves the same inequality.

The kernel checks positivity and the weighted transition inequality on 5,329 states.  The proof sums over histories in a finite box, counting the tilted value only when the box contains a window of radius `depth + 3` about the starting point.  This condition passes to every continuation because a decision consumes at least one unit of depth.  The window contains all seven clocks in the transition inequality.  Poisson summation gives the exponential moment bound.  At almost every clock history the window condition holds for every large box.  Fatou’s lemma gives the bound on the line.

The tilted maximum uses the real score `k + p x`.  Independent continuation gives superadditivity of its mean.  The depth bound gives exponential integrability, and the mean divided by time converges to its supremum.  Corollary 2.2 applied at `⌊at⌋` gives `g(a)+pa ≤ v(p)` for each interior direction.  Continuity gives the inequality at the endpoints.  At slope one Jensen’s inequality and the tilted moment bound yield Proposition 4.1.

For the opposite bound in [§5](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L649-L674), sum the early-hit estimate over all integer displacements and nonnegative scores.  Adding a positive error to the exponent leaves a summable factor in both indices.  Taking the time limit and sending the error and exponential parameter to zero gives the dual formula for every tilt.

The grid law is a finite product of independent interval laws.  Concatenating the ordered histories gives the clock law for the full duration.  A moving strip selects a finite set of sites on each interval.  Two strips with disjoint site sets at every interval read independent histories, even when their time intervals overlap.  The proof extends to any pairwise disjoint family.

For interval lengths changed from `tᵢ` to `uᵢ`, the likelihood has second moment `exp(∑ |Dᵢ| (uᵢ−tᵢ)²/tᵢ)`, where `Dᵢ` is the site set in interval `i`.  For `n ≥ s³`, `|Dᵢ| ≤ C s`, `uᵢ = 1`, and `tᵢ = 1 − γs/n ≥ 1/2`, the factor is at most `exp(2 C γ²)`.

For any tests on independent time intervals that persist under extension, split at the first witness.  Independence of the remaining intervals gives a bound of `p^d` for an ordered list of `d` tests of individual probability at most `p`.  The itinerary and multiplicity counts give a bound of `196^N` on the number of lists for `N` pieces.

- [x] Prove that strip crossings of length at most `Cs` have probability tending to one for every fixed `C`.
- [x] Exclude fast crossings of a strip using disjoint trials and the tilted mean bound.
- [x] Deduce the upper bound on the first rare length from the fast-strip estimate.
- [x] Extend a crossing to coarser mesh times given the connecting paths.
- [x] Bound the probability of a missing mesh connection.
- [x] Exclude a corner assuming the crossing estimates.

For strips with prescribed start and end times, the proof uses at most `s` translated trials of length `n ≤ C s³` on a grid of independent intervals of duration between one half and one.  The initial paths to those strips cost at most `η j s` at trial `j`, except on a set of probability at most `6/s⁶`.  For any bound `D` on the time at which the last trial ends, let `f` be the nonnegative difference between the limiting tilted rate times the duration and the tilted mean.  A record maximum of `f(H) + δ H/(D+1)` occurs at some `H ≥ D`.  Then `f(H−k) ≤ f(H)+δ` for every `k ≤ D`.  On each first-success event, independent continuation to this common horizon bounds the expected gain.  A success probability bounded away from zero contradicts that bound as `s` increases.

The first rare length lies below `s³` by time compression and above every fixed multiple of `s` for large scales.  At a record scale, each finer mesh interval has enough disjoint crossing trials to give a summable bound on the probability of missing any connection.  The extension argument uses at most 16 connections per level.  Summing their costs bounds the change in defect when moving both ends of a path to the coarser mesh.  The grid estimates in [§5](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L625-L966) suffice for Theorem 5.1.

For [Lemma 5.2](KPZ/FreeWindow/Translated.lean), rounding the terminal time up costs at most one unit of time.  Enlarging the strip by three sites covers the partial time cell and the translation to an integer center.  This gives the bound for all real durations $0<t\le Cs^3$.  For [Lemma 5.3](KPZ/FreeWindow/Theorem.lean), the record lengths refer to the [continuous path event](KPZ/FreeWindow/Trajectory.lean).  Its probability is at most the grid probability at twice the width.  Shifting the dyadic index up by one gives the [bounds on finer scales](KPZ/FreeWindow/Records.lean) for the mesh proof.  The [lower bound on the lengths](KPZ/FreeWindow/Length.lean) uses a fixed number of pieces of length $\lfloor s/2\rfloor$ and a final wait.  To check [measurability for arbitrary endpoints](KPZ/FreeWindow/Cuts.lean), include the upper time limit and the countable set of times when either strip boundary hits an integer.  At every other possible terminal time, right continuity and the strict defect inequality permit extension to a rational time.

For the witness count, divide each unit interval into `d` equal parts.  In a fixed box `B` up to integer time `n`, the probability of two or more rings in any one part is at most `n |B|²/d` after summing over all the parts.  On the complement, the cuts in the proof separate the witnesses.  Filling unused parts with empty histories rounds each test to a block of whole units.  The proof sends `d` to infinity before enlarging the box.

## Penalized layers

The bit at a site is one when the clock history of that site in the layer is nonempty.  The product of the pushforward laws gives independent layers.  The single-site law assigns probability `1 − exp(−τ)` to one.  Independence on disjoint site sets gives independence within a layer.  Relabelling the sites commutes with taking these bits.

Appending paths and translating the second block prove superadditivity of the point-to-point mean for reachable endpoints.  Replacing one layer changes either maximum by at most `1 + Λ`.  For a bounded measurable function of independent layers with change at most `c`, integrating out all but one layer gives a function with range in an interval of radius `c`.  Induction using Hoeffding’s lemma bounds the centered exponential moment by `exp(n c² t²/2)`.  Summing the bounds at `t` and `−t` handles absolute deviations.

The shifted block reward adds `Λ` per layer, so every path earns a nonnegative amount.  At speed `u` per layer the supremum runs over feasible fractions `a n` of repeated blocks `(n,x)` with `|u − a x| ≤ 1 − a n`.  Rounding down the number of blocks preserves feasibility.  This gives convergence along multiples, concavity on the closed velocity interval, and uniform convergence on compact interior intervals.  Dividing the unshifted rate by `τ` restores physical units.

The expected maximum absolute error over the `2n+1` endpoints is at most `(1+Λ) √(2n log(6n))`.  The tilted maximum differs from the maximum of the tilted means by at most that random error.  The latter deterministic maximum is superadditive.  Its limiting rate equals `V Λ p` by the supremum formula.  This proves [the mesh speed limit](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L1073-L1085) in `L¹`.  The same bound gives `L¹` convergence to the shape along arbitrary sequences of attainable endpoints in a compact interior velocity interval.

Each crossing of two diagonals gives a common vertex.  Returning along the other half earns at most the stay reward.  Paths with oppositely ordered endpoints meet at a vertex and can exchange their remaining edges there.  Maximizing the total reward after the exchange gives the quadrangle inequality.

For [Lemma 7.1](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L1088-L1168), split a path at the first jump from an empty site.  The preceding part lifts to a Poisson path.  For each possible cut, the histories before the jump and the bit layers after it are independent.  Summing the point weights from §5 over displacement and score gives a factor `K ≤ 2(1+(1+v)/ε)²`.  The exponential moment of the tilted maximum over `n` layers is at most `K(A+KB)ⁿ`, with `A = exp((exp(z v(p)+ε)−1)τ)` and `B = 2 exp(z(|p|−Λ))`.  The geometric sum over cut times proves the bound by induction, avoiding a count of complete jump records.  For `z = 100 log(Λ)/Λ` and `ε = z²`, the correction `KB` is at most `z² τ` eventually, uniformly on bounded tilts.  Jensen’s inequality and support lines give the two upper estimates.

For the lower estimate, use `Λ^11` layers in time `Λ`.  A Poisson path in the box of radius `10Λ` lifts whenever the box contains at most one ring per layer.  The short path estimate and the bound on multiple rings give failure probability at most `(C+442)/Λ³`.  A fallback path pays at most `Λ|x|`.  Taking expectations bounds the loss on the grid.  Concavity and the interior slope bound for `g` then give uniform error `O(√(log Λ / Λ))`.  The speed bounds of §§3–4 leave a gap greater than 0.006 at velocity 199/200, so the penalized gap eventually exceeds 1/200.

The additive correction uses the averages of minimum charges with a free endpoint.  For each edge, the differences of the averages have bounded first moments.  A common ultrafilter gives weak limits as signed measures on the compact product of bits.  The densities of the absolutely continuous parts preserve linearity and order.  The one-sided bounds give nonnegative means.  Comparison with the shape along vertical paths forces the vertical mean to vanish, and opposite moves give the two other means.  At a crossing, the smaller incoming corrected charge defines the value.  The resulting defect is nonnegative almost surely on all finite directed paths.

- [x] Prove the planar path comparison, shape convergence, and concentration estimates for the penalized graph.
- [x] Bound the penalized speed from above by the Poisson speed plus a uniform error for bounded tilts.

## Gradient evolution

The [identity in §6](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L967-L1014) is `B Uᵢ = Uᵢᵀ B`, where `B` assigns each site its height after a prospective ring.  For almost every clock history, a finite box determines each output height for all initial profiles.  This proves continuity in the product topology.  Pinning an initial height at zero recovers heights from gradients up to an additive constant.  Composition, translation, and reflection therefore pass to the gradient laws.

Average the laws at `n²` grid points with spacing `1/n`.  A ring at one of two neighboring sites during a unit interval controls the corresponding sign of the gradient through the height increase there.  Summing over the grid telescopes, bounding the first moment of each coordinate uniformly.  This gives tightness and a weak subsequential limit with both spatial symmetries.  Truncating the height increase gives the upper bound `vt` on its expectation in the limit.

The time averages converge along a subsequence to a stationary law.  On bounded functions of finitely many slopes, the expected effect of an extra interval of length at most `1/n` vanishes uniformly, since a change requires a ring at one of finitely many sites.  Reflection gives zero mean slope.  Applying a maximizing flat path to the pinned initial profile then gives a lower bound on the mean current by the flat mean.  Additivity and the mean speed limit give equality with `vt`.

Applying the prospective-height identity to a finite product of updates gives reversal of the prospective score matrix.  The finite-depth bound identifies each matrix entry on the line.  Intersecting the sets of full measure proves the identity simultaneously on every countable family of specified intervals.

For any finite set of real endpoints, the consecutive intervals carry independent clock histories.  Joining adjacent histories preserves their law.  Refining a partition therefore preserves each finite joint distribution.  The projective limit defines histories on all real intervals, including intervals before time zero.  Its increments on disjoint intervals are independent.  Concatenation holds almost surely at each fixed cut.  The finite partitions determine the joint law uniquely.  Reversing each history and reflecting all times gives a common reversed clock process.

To include stationary slopes, start at the first endpoint of a finite partition with the stationary law of Theorem 6.1.  Invariance under evolution makes these laws consistent under refinement, including when the initial time moves earlier.  At each deterministic time the state and the entire future clock process have product law.  Pinning the height at the origin and subtracting `vt` gives centered increments.  Over a fixed interval the reversed kernel realizes the variational maximum.  The set of maximizing starts is finite almost surely by the path depth bound.  Maximizing paths split at deterministic cuts.  Their maximizing sites transform with space and time translations and with spatial reflection.

For the stationary height, `Fields.first_moment` assumes the local passage estimate at speeds up to 0.99.  It bounds the sum of the expected maximum absolute spatial increment over radius `R W(t)` and the expected absolute time increment over duration `t` by `C(1+R)β(t)`.  The proof uses stationarity and independence to absorb the contribution from inaccessible pairs into the expected spatial maximum.

## Shape separation

The local paths use a site at every layer, with a stay in place of any return through a crossing.  Each move depends on bits and auxiliary inputs within distance ten of both nominal endpoints in scaled coordinates.  Translation by one period preserves the input law.  The offsets of the corrected charge at the two endpoints therefore cancel in expectation.  Grouping `k` periods gives the price inequality `b(kn,w) ≤ k b(n,w)`.

For fixed Λ, long pieces of a prescribed displacement have expected reward per unit time close to the limiting shape.  A sufficiently long period fits a box around each piece within the allowed region of dependence.  Repeating the pieces gives the fixed-Λ price estimate of Lemma 8.2.  For increasing Λ and periods of length at least `(log Λ)²`, logarithmic block durations suffice.  Confining the paths to boxes of radius `10m+1` for duration `m` controls the cost of two or more Poisson rings in a layer.

The change of width uses three roads per block.  The maximum of a new positive road and the minimum of the previous positive road and an intermediate negative one follows the desired direction.  At each step the planar inequality bounds its defect by the sum of the three defects.  This gives `C = 3L` in Lemma 8.2(iii).

For the price floor, the covariance with the number of occupied sites in a box equals the bit density times the expected sum of the changes from setting one bit to one.  For `m = n Λ¹⁰`, the variance of this count is at most `10n²` if there are at most `10nm` sites.  For a monotone cost clipped to [0,1], at least m/2 changes of size 1/2 with probability at least 1/2 imply covariance at least n/16.  Nonnegativity of the variance of the count minus 160n times the cost gives a constant lower bound on expected cost.  This argument avoids resampling the box.  A union bound over starting sites, move sequences, and subsets of layers gives at least m/2 vacant departures on every path with probability at least 3/4 for Λ ≥ 3.

Two paths traverse the sides of a parallelogram in opposite orders.  Taking minima and maxima fixes common endpoints at the deterministic layers −D and 401D, where D is the period in layers.  In a strip near the first path the second path ignores all the bits.  On the event of small total defect, changing an empty departure raises the clipped excess of the second path by at least 1/2.  Applying the covariance bound yields a price of at least 1/24120000 once Λ ≥ 3 and nw ≥ 1000/s.

For each positive level below the gap, continuity gives a width.  Convexity of the deficit bounds consecutive width ratios from below.  Rounding to multiples of the admissibility modulus gives a width in the required interval.  Using Lemma 8.2’s upper estimates, a least admissible length exists and the first budget grows at most as `(1+log Λ)²`.  At a sharp step the improvement and rewidth estimates imply a budget decrease by at least a factor of two.  The argument tracks divisibility of the lengths and the number of iterations before the first admissible change of width.

The sequential conclusion of Proposition 8.4 implies a uniform finite bound.  If no bound worked, the counterexample for each integer k would have spatial period and both growth ratios at least k and would fail for all multipliers through k.  The resulting sequence contradicts the existence of one multiplier that works infinitely often.  Denote the uniform threshold by T.  At an exceptional step, grouping to a budget between `(T+1) max(βᵢ,βⱼ)/f` and twice that quantity guarantees both the mesh bound and a large enough spatial period.  After `log₂(4(T+1))` sharp steps, both growth ratios are at least T.  Recovery now gives the jump bound with factor `2(T+1)²`.

The [counting argument in §8](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L1560-L1591) uses the price floor, the factor of two decrease on sharp steps, and the upper bound after an exceptional step with many sharp steps ahead.  Induction at the last price jump bounds the number of sharp steps in terms of the initial price and the number of exceptions.  Each exception decreases the sum of two consecutive logarithmic widths by at least `log(1+δ)`.

At step `k`, choose `Λ = R^k` for a fixed integer `R` with `R f² > 1`.  The logarithm of the initial price grows sublinearly, so the width at level `y f^k` is at most `exp(−c k)`.  The error in Lemma 7.1 is `o(f^k)`.  Comparing at this width and using monotonicity of `v−g` gives the power bound by rounding `−log |a| / c` up to an integer.  `Separation.power_separation` uses Lemma 8.2, Proposition 8.3 at factor 1/4, and Proposition 8.4.

The local estimate of §9 for nearby transverse marks uses a minimum of two roads.  The expected absolute error of approximating their signed charge difference from inputs in the box of radius 30 is at most 25β.  Conditional projection onto overlapping boxes permits removal of a strip when a route avoiding the strip approximates the cost in mean.

At two marks within R boxes, the expected absolute difference between the residuals of the local approximation is at most `120600(R+1)β` when the three road prices are at most β.  Averaging with the reflected formula gives reflection covariance.  Subdivision gives the bound for R greater than one.  The corrected charge over one full period has expected absolute value at most `120601β`.  The supremum of the cost of switching at a common vertex of two such periods has expectation at most `1085404β`.

[Lemmas 9.1 and 9.2](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L1619-L1755) use a local potential at each occurrence of a labeled road.  Within a period, the potential subtracts a linear fraction of the corrected charge from the physical charge accumulated to the vertex.  This makes the corrected charge proportional to the elapsed time.  Summing the period bounds controls all subintervals, switches, and residual differences in a finite window.  The Lean bounds use the unnormalized charge and a common upper bound on the mean prices.  Dividing by β gives the paper’s units.

For a road determined by a strip and private inputs, average the potential over fresh exterior bits.  When comparing at a mark, locality permits replacement only inside the box of radius 100 around the mark.  The potential 201 periods later then agrees in both environments.  Physical charges cancel along the shared path, so two sums of 201 corrected charges bound the error at the first mark.  Interpolation gives the estimate over the whole window.

## Sparse lists

For the [sparse-list estimate](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L1846-L1868), count sets of distinct sites that a route of length L can visit from a prescribed origin.  Weighting each step of length d by `exp(−a d)` and summing in each coordinate gives the bound `exp(aL)(9/a²)^k` for k sites and `0 < a ≤ 1`.  If joint probabilities on distinct sites are at most `p^k`, the expected maximum count is at most `12(L+1)√p`.  For `6√p ≤ 1`, take `a = max(6√p, 1/(L+1))`.  The terms after `⌊aL⌋` sum to at most `36p/a²`.  This includes p equal to zero.

Integration over thresholds gives the bound for nonnegative weights.  For dependence range R in the maximum norm, sites of a fixed residue class modulo `R+1` in each coordinate are independent.  Summing over classes, allowing b visits per site, and using the sum of the coordinate distances in the count gives the constant `24b(R+1)²` in `Lattice.RangeBound.sparse`.

For independent weights in [0,B], the maximum on distinct sites has variance at most `(L+1)B²` in the sum metric.  For a function decreasing under deletion, replace one coordinate at a time by its independent copy in the second factor of the second moment.  Exchangeability removes the value at the deleted coordinate from the first factor.  The expected product of the remaining differences is bounded by the expected squared deletion loss.  At most L+1 coordinates on a maximizing route can have positive deletion loss.  Chebyshev and Borel–Cantelli at lengths `2^k−1` give the simultaneous estimate at fixed mesh for all large lengths, with twice the leading constant and arbitrary positive slack.

For a tail at most `M/u^(2k+2)`, retaining only values above A gives the upper bound `2√M/A^k` on the tail integral.  A junction candidate of each sign minimizes a local cost among 32 independent parallel roads.  The resulting field has a tail of order 32.

The first common vertex of the two selected roads defines the junction.  Translation invariance gives equal means of the residual potential at any two prescribed junctions.  A path chosen after observing the environment has nonnegative expected corrected cost between them whenever the cost is integrable.  For junctions separated by at least J in time, a list of intermediate sites within a fixed distance of the joining line gives connections in a common corridor if the absolute slope is at most ν and `(1−ν)J ≥ 100002`.

For a fixed mesh, the savings variable on a square is nonnegative and bounded.  The map `(i,j) ↦ (A(i+j),B(i−j))` gives independent copies when both spacings exceed the dependence range.  For A sufficiently large relative to B, the square size, and the minimum separation of junctions, every increasing chain admits the required connections.  Nonnegativity of the expected cost gives a linear bound on the expected maximum along a chain.  Bounding the largest of the independent copies by this maximum gives the inverse-square tail.

## Comparison with increasing chains

[Baslingker, Spivak, and Virág](https://arxiv.org/abs/2611.24341) compare greedy lattice animals to last-passage times.  The special case needed here has bounded weights at each fixed mesh.  Section 13 takes the length limit first.  In §9, repeating the optimizing tour in m disjoint translated boxes of radius L costs at most `m(4L+1)` in the sum metric.  Translation invariance and a bound `An+D` at all large lengths n thus give the bound `A(4L+1)` at every L.  This permits an additive error depending on the fixed mesh.

For a segment with horizontal span H and vertical span Y, the lower estimate uses `H−4(Y−H)²/H`.  When this expression is positive, points in the middle half and within `sH/16` above the line are strictly inside the rectangle for `0 ≤ s ≤ 1`.  Inserting one of these points costs at most `s²H/8` in this estimate.  If `sH ≥ 32`, the band contains at least `sH²/128` lattice points.

At each dyadic weight the conditional distribution below that level and an independent Bernoulli variable reproduce the site law.  A marked point inside an open rectangle divides it into two open rectangles.  The mark contributes the full new weight while both subrectangles retain their old scores.  The random choice of the mark depends only on the new layer.

For a weight w with conditional probability p, set `s³ = 8192 p w²` and `r = min(1,s)`.  The lower bound for the mean on an open rectangle is `min(1,T)(H−4(Y−H)²/H)/65536 − w/8`, where T sums the squared s values up to that weight.  If `r²H` lies between `2048w` and `4096w`, a mark occurs in the band with probability at least one half.  Its expected gain pays for both subrectangle errors, the detour, and the increase in the coefficient.  Bisection gives the same bound without the additive error on all longer rectangles.  On shorter rectangles the old estimate suffices.  Applying this to squares gives T below one whenever the linear growth coefficient for increasing chains is less than 1/65536.

For the reverse inequality, the sum over routes starts with the empty route.  In each other term, the first step from z to y contributes `exp(−a|z−y|/w)` in Euclidean distance.  The site contributes `exp(1+f(y)/w)` if its weight is positive.  Deleting y from the remaining sites enforces distinctness.  Averaging over marks increases each site factor by at most `p exp(2)`.

Changing a to `a+s²` bounds the sum for the new weights by twice the square of the previous sum at scale `2w`.  The key estimate sums the two-step cost via y.  Projection onto the direct segment leaves a transverse penalty.  For positive s, geometric series along the two axes bound the sum relative to the direct step by `108 w²/s³`.  When s is zero, there are no marks.  Multiplication by `2p exp(2)` gives at most one.  Induction on the number of remaining steps proves the comparison.  Integrating the logarithm over the layers gives the upper bound `(1+T)L+2^n−1` on the mean maximum over tours of length L through n dyadic levels.

For independent copies of a bounded nonnegative variable, suppose the up-right mean is eventually at most `Cm+D` on squares of side m, with C positive.  Divide the weights by `2^17 C` and round down to the nearest dyadic level, using zero below one.  The original normalized weight is at most twice the rounded one plus one.  The estimates above and replication give the bound `2^20 C(4L+1)` for every L, independent of D and the weight bound.  Splitting into residue classes gives the first inequality of `(list-y)`.

For the change of coordinates in Lemma 9.3, take `m = ⌊F⌋`.  The permutation `(t,x) ↦ (m t + (x mod m), ⌊x/m⌋)` has an explicit inverse.  Exchanging axes and translating the rows by integers allows a Lipschitz shear.  The rounding error on each independent grid is at most `2m+2`.  A polygon of coordinate variations u and v that comes within distance τ of each selected site gives a tour of the permuted sites.  For sufficiently separated sites the length is at most `2(mu+v/m)+4(2m+2+mτ)`.  This argument allows any order of visits.

For a nonzero offset k of maximum norm at most D in an independent grid, the field of minima at x and x+k has dependence range D.  The inverse-square bound gives a fourth-power tail for the minima.  The sparse-list estimate gives a bound of order `(L+1)/A` for their contribution above A, both in mean and eventually almost surely.

Retain strict local maxima over the fixed neighborhood.  For each discarded site, some neighbor has value at least as large.  The minimum at that offset equals the discarded value, even for ties.  The sum of the bounds for all nonzero offsets therefore controls the discarded values.  For the retained sites, the permuted grid has the original independent law.  In `Savings.compression`, C depends only on the spacings, box size, and multiplicity.  The second constant also depends on F, the tolerance, and the Lipschitz bound for the shear.  Both estimates are uniform in the setup and the cutoff.  At each fixed mesh the almost-sure bound holds simultaneously over all sufficiently large lengths and all nonnegative variation budgets.

- [x] Remove the additive error by replication.
- [x] Prove the lower bound for directed chains by inserting one high site near a straight segment at a time.  Compare with the [shape estimate for last passage percolation](https://arxiv.org/abs/2611.24319).
- [x] Bound the sum over ordered refinements on the lattice.
- [x] Compare the two bounds for independent bounded site weights.
- [x] Prove the compression estimate for savings in Lemma 9.3.

## Choice among finitely many curves

In the [finite-choice argument](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L1982-L2006), let `P_S f` denote the average over the coordinates in S.  The difference between the expectations of `f log(P_S f)` and `f log(P_{S∪{i}} f)` is at most the expectation of `f log(f/fᵢ) − f + fᵢ`, where fᵢ deletes coordinate i.  The tangent inequality for log leaves the term `(fᵢ/P_{S∪{i}} f)(P_S f − P_{S∪{i}} f)`.  Swapping coordinate i with a fresh copy proves that its mean is zero.  The sum over the coordinates gives the entropy bound.

Each site on a maximizing tour contributes at most its weight to the loss under deletion.  For the maximum S in units of the weight bound this gives `log E exp(tS) ≤ (exp(t)−1) E S`.  In §13, the same collision cost bounds the discarded weights for every choice of signs.  Taking the maximum after permuting the sites adds at most `2r k log 2` per class for k signs and weights in [A,2r].  The bound in `Savings.sign_mean` uses `log 2 ≤ 1`.

## Local tests

The maximum in §10 ranges over endpoints in a fixed box.  Finiteness gives a measurable selection of a maximizing displacement and its cost.  The inverse-square tail for the savings and a backup path through the junctions give uniform integrability of the test and the selected cost.  Integrating above A gives the bound `2M/A` for both.

The choice of each new trial depends on the previous displacements.  A translated trial on fresh layers has the prescribed law and is independent of the previous choices.  A maximum over the possible end positions and a twelfth-moment bound give a buffer cost of order `(T+1)^(1/12)` in the second moment norm.  In `Tests.repeated_test`, padding the two outer junctions to deterministic layers costs a bounded amount at fixed mesh.  Apply the tilted mean bound and pass to the limit in the number of trials.  A supporting line to the mesh shape at the mean velocity gives the repeated-test inequality.

In `Hull.max_support` the inequality `h u − a ≤ K` on the attainable region is equivalent to an asymptotic upper bound on the mean test maximum.  For each fixed radius factor and positive ε, the bound `(K+ε)T` holds for all sufficiently large durations T and then for a set of meshes in the ultrafilter.  The two directions use selection and repetition, respectively.  The region is closed, convex, and invariant under reflection in the cost axis.  A countable family of eventual mesh properties admits a common subsequence when the ultrafilter refines the cofinite filter.

[Lemma 10.1](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L2116-L2125) holds jointly in the duration and the mesh along the filter defining attainability.  Repeated trials approach the desired slope.  A reserve at the end permits a fixed endpoint.  The compact velocity bound follows by taking finitely many neighborhoods inside the range of attainable speeds.

For any prescribed strip and fixed endpoints, the attainable costs form a finite set.  A path minimizes cost if it satisfies every feasible rational threshold.  The first such path in a fixed enumeration is measurable and depends only on the strip, the two endpoint boxes, and bounded time padding.  For speeds below ν in absolute value, the straight connector stays in the same strip for every sufficiently long duration.  The selected cost then satisfies the connector bound even on failure of the test at the preferred price.

The [local lower bound](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L2171-L2178) uses the support inequality on the attainable region.  The expectation bound and a lower comparison near the supporting line control the upper tail of a local test.  A finite grid of test locations and short connections cover every pair of available cuts.  In `Lower.exact_lower` the probability bound applies to an event determined by the padded box.  The linear price changes by at most `|h|+|K|` per endpoint when passing from tile indices to exact scaled coordinates.  The same rounding bound puts the selected path of Lemma 10.1 inside the exact tube.

## Slow intervals

In `Panels.projection`, a fixed supporting line bounds the distance crossed in a short strip.  The estimate charges a constant for each part, a sum of rare local errors, and the high tail of local costs.  The sparse-list bound controls the errors simultaneously along all sufficiently long tours.  Sorting two walks at common layers preserves total reward, including when a cut falls at the middle of an edge.  A measurable event suffices for every tour above a given length.  Summing a translated inequality between contacts and telescoping the costs gives the deterministic variation estimate in `Panels.length_det`.

In `Panels.regulation`, a positive supporting slope absorbs the small multiple of variation from the rare terms.  With probability tending to one, all paths of bounded payment then satisfy a common linear bound on variation and on negative costs between contacts.  The payment uses the two unmarked endpoints of the full path.  The tour and displacement bounds hold simultaneously at every interval length.

At fixed mesh, `Panels.endpoints` bounds the change in cost, time, and displacement on moving to contacts near the endpoints.  The bound is linear in the width of the two discarded ends.  Under an upper bound M for attainable speeds, `Panels.excess_bound` controls total excess on consecutive intervals including the last truncated interval.  With the trace-tail assumption, `Panels.long_price` gives the lower bound for every supporting line.  The proof compares variation and payments on overlapping blocks.  An increasing function controls cumulative negative costs, so the shifts in the block endpoints contribute at most a fixed multiple of its final value.

The bounds `Panels.length_cuts`, `Panels.excess_exact`, and `Panels.long_price_cuts` use exact coordinates.  They allow bounded end offsets at each fixed mesh.  In the excess estimate a collection of windows may use each block at most k times, for any fixed k.  `Panels.omitted` bounds the sum of negative costs of short collections of intervals of the original path under the trace assumption.  Proposition 11.4 follows directly from the cumulative budget, bypassing the projected parts of Lemma 11.3.

In `Panels.cover_event`, the signs of the displacements in intervals of length T select a curve of slopes ±M.  The remaining vertical variation is bounded by the starting distance plus MN minus the sum of absolute displacements plus eight times the total excess on shorter intervals.  This gives the curve cover used in §13.

The [conditional success estimate](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L2569-L2640) uses k squares with m independent centers each and single-center hit probability p.  The event H of at least one hit per square has probability `(1−(1−p)^m)^k ≥ (mp/(1+mp))^k`.  The exterior event B on which success has conditional probability less than q is independent of H.  Therefore `P(B)(P(H)−q) ≤ P(H ∩ failure)`.  Each choice of centers costs at most `(k+1)δ p^k` in failure probability if the connecting legs fail with probability at most δ and each attachment fails with probability at most δp.  An attachment may depend on its own hit.  Summing over all m^k choices and taking q ≤ P(H)/2 gives `P(B) ≤ 2(k+1)δ(1+mp)^k`.  The tail bound in §9 bounds mp.  In `Activation.saving_trial`, the lower bound `p ≥ r^(−2−1/(8(k+1)))` allows q = r^(−1/4) for all large r.  The argument uses the original probability law throughout.

The proof of `Trials.conditional_success` places square i at fraction `1/3 + (i+1)/(3(k+1))` along the segment, with i starting at zero.  The grid step exceeds twice the support radius.  A margin in the speed bound absorbs rounding and a fixed guard interval on each side of each saving.  The local cost bound with tail of order 32 controls the two attachments.  Between guards, Lemma 10.1 supplies a path at bounded linear cost.  The dependence interval of each connection stops before the support of the next saving even when their spatial boxes overlap.  Each hit then gains at least r/2.  Choosing k large enough gives the prescribed negative price.  The proof holds uniformly over the comparable durations and interior velocities in the statement.

In `Access.to_start` and `Access.from_end`, each contact within distance 2B of a bin center can reach the trial entrance eight bins later or be reached from the trial exit eight bins earlier.  The access cost is bounded by a constant times the largest light cost of a tour of length 20B starting at the center.  The bound holds for every contact in the bin.  Its expectation is O(B).  The radius in `Trials.conditional_success` can be chosen before the required saving rate, so increasing the latter to pay the access costs preserves the bound on the range of dependence.

The [last step of Lemma 12.1](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L2725-L2756) admits a direct covariance proof.  Write Pᵢ for averaging over the middle of trial i, Fᵢ for its success indicator, and G for the indicator of a large defect of the alternative.  Let Eᵢ be the exterior event on which PᵢFᵢ ≥ q and Pᵢ(FᵢG) = PᵢFᵢ.  A trial for which any successful replacement forces G satisfies the second equality, even if the original choice depended on the whole path.

For increasing Fᵢ and G, Harris’s inequality makes Pᵢ(FᵢG) − PᵢFᵢ PᵢG nonnegative.  On Eᵢ the difference is at least q(1−PᵢG).  Integrating gives q E[1_{Eᵢ}(1−G)] ≤ Cov(Fᵢ−PᵢFᵢ,G).  Disjoint enlarged supports imply variance at most m for the sum of m centered terms.  Thus `Activation.family_bound` gives q E[∑ 1_{Eᵢ}(1−G)] ≤ √(m P(G)).  With m of order (L/T)² and P(G) of order 1/T, the fraction of opportunities relative to L/T vanishes when q√T tends to infinity.  In `Access.splice`, the contacts on the original path provide the two ends of the replacement.  Every cell before the entrance or after the exit lies outside the resampled time range.  The junctions stay fixed, and the payments and endpoint corrections on both outer segments stay unchanged.

The event G in `Access.Beats` asks for a path costing at least r/2 less than every path avoiding the resampling region.  It is measurable by countable enumeration of itineraries and increasing with the bits in the region when the two endpoints depend only on the exterior.  If one exterior path has defect at most D, then `Access.Ends.integral` gives `P(G) ≤ 2 E[D]/r`.  An original path with defect at most r/2 and a successful replacement saving r forces G on the resampled input.  Comparing against every exterior path here avoids selecting a particular one measurably.

`Access.slow_payment` bounds the indicator of a slow interval by the indicator of a failed test, a normalized increment of cumulative negative costs, the block defect terms, and the opportunity indicator.  The negative-cost increments sum to at most twice the total.  `Access.missed_bound` uses the sparse-list estimate for the union over allowed terminal offsets.  For every block of m time intervals the proof uses at most `(Lm)²` bins and a common bound of `L²/2` on expected defect.  `SlowIntervals.expected` applies the covariance bound for each offset and residue class.  After summation the expected count per interval is at most `2L²/r + C L² r^(−1/4)`.  Here C depends on the aspect ratio and the support radius.  The access budget is chosen after these two parameters.  The charge bound then determines the saving required of the middle trial.  The proof `SlowIntervals.no_slow` assumes the construction of the later path and of the two routes in `SlowIntervals.Window`.

At layer 4jL, a road with slope of alternating sign has its anchor at spatial coordinate zero.  On each interval of length 4L, `Later.arc` takes the maximum of the two roads from adjacent anchors if the left road slopes down and their minimum otherwise.  The ordering at the endpoints gives exact agreement across joins.  The sorting inequality bounds the expected defect by the sum for the two roads.  This gives 8β on a full interval.  Nonnegativity bounds the last partial interval, so `Later.partial_budget` gives (2n/L+8)β over n layers.  The same bound of 8gβ holds for one arc between opposite slopes g intervals apart.

In `Later.enclosed`, the earlier and later periods have ℓ and L layers, and W is the ratio of their spatial displacements.  A trial lasts Tℓ layers.  Take m = 1 + ⌊L/(Tℓ)⌋.  From Wℓ ≤ CL and T ≤ sW we get W ≤ CmT and mTℓ ≤ (1+sC)L.  Hence a block uses O(m²) possible bins.  An arc starting at an even anchor more than 100 periods before the block and ending at an odd anchor far enough after the block passes below all the resampled cells.  Both endpoint labels depend on the exterior.  The two defects divided by the earlier price bound the cost in `Access.Ends.Detour` and `Access.Ends.Spans`.

At a fixed mesh the path stays in a bounded interval.  Comparing the potential at its endpoints to a passage from zero to zero costs a bounded number of layers at either end.  The interior shape estimate and Markov’s inequality for the defect prove the upper bound on long-run price as ℓ/L tends to zero.  Under the support hypothesis, `Later.Periods.no_slow` now proves Lemma 12.1.  Proposition 13.1 follows in `Later.Periods.trace`.  The long-path lower bound applied to the zero support then gives the other half of `Later.Periods.price_limit`.

## Large savings on the trace

For [§13](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L2761-L2788), δ is positive and r is the largest integer between A and H for which `P(Y ≥ r) ≥ r^(−2−2δ)`, or zero for an empty set.  For weights between A and H that exceed 2r, the square root of the upper tail at u is at most `(max(A,u)/2)^(−1−δ)`.  Integration gives `2^(1+δ) (1+1/δ) A^(−δ)`.  This argument avoids dyadic levels.  The sparse-list bound controls these weights and the one-site tail controls weights above H in a deterministic tube.

The remaining weights belong to [A,2r].  For at most `1+N/(Kr)` signs, the expected maximum divided by N has leading terms of order `1/K` and `1/F` under the curve bound.  The fixed-mesh term tends to zero.  In `Trace.savings_small` the order of choices is the tube cutoff factor, F and K, the cover tolerances including δ, the threshold A, the mesh, then the path duration N.  In `Trace.NoSlow.small_tail`, confinement and the tour bound give `InTube`.  If some attainable speed exceeds the bound D on total movement per unit time by two, the slow-interval estimate at speed D+2 forces each sufficiently high retained level to be absent.  Otherwise the supremum of absolute attainable speeds, including zero, is finite.  Approaching it from below bounds the sum of absolute displacements.  The final incomplete interval costs at most one interval of length Kr in this comparison.  Together with the excess estimate this gives `Covered`.  The proof `SlowIntervals.later_trace` derives the tour and excess estimates from §11 and uses the bound on slow intervals.  Applying the long-path price inequality at zero slope shows that every support constant at that slope is nonnegative.  Reflection and convexity then give `(0,0)` in the attainable set.

For [Lemma 13.2](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L2869-L2953), the marginal inverse-square bound allows logarithmic divergence of the square-root tail integral.  The [Martin estimates in Janjigian’s LPP library](https://github.com/cjanjigi/LPP/blob/aed266c9cd28dde9f8b1744603dd37621472c0f7/docs/guides/martin-2004.md) use this integral.  The zero-cost path estimate supplies additional information.

For a nonnegative field f, let V(x) be the maximum sum over sequences from the origin to x with strictly increasing times and unit speed bound, excluding x.  Then `Narrow.cumulative` is 2V(x) + f(x).  Its increase from x to y bounds f(x) + f(y) whenever x precedes y.  Subtracting a multiple of this potential for the large local charges from the residual price makes each slow connector cost at most a fixed multiple of its duration.  A positive saving between two such connections reduces that upper bound by its value.

The independent samples in `Narrow.Grid.site` come from a sublattice of spacing ρ greater than twice the dependence radius.  A square of side mr maps injectively into a rectangle of height a = ρr and length b = 32m²a.  Distinct ordered sites more than mr apart map into strictly later rectangles.  Failure means that either the initial vertical traversal of duration b − 4a costs more than a or some saving within distance b exceeds A.  For fixed m the dependence radius in rectangle coordinates is independent of r.  With zero cost at zero speed, choosing r large and then A large gives an expected number of failures at most (L + 1)a/b on the best list of length L.

In `Narrow.Grid.retained_price` the price differences telescope along the ordered sites that survive deletion of close pairs.  The two residuals have the same integral by translation invariance.  The cost of a chain in a square of side n is at most
`(1 + 8Hk) a (2⌊n/(mr)⌋ + 2) + C(mr)(2n + 1)/A`
in expectation.  Here H depends only on P.  Taking m = k² makes the first coefficient of n tend to zero.  The same choice makes the light-tail bound of order k⁻¹⁵ sufficient on rectangles of aspect ratio 32k⁴.  After fixing k and r, increasing A controls the second coefficient.  `Narrow.all_lists` applies the independent comparison of §9.  The bound is bε(L + 1) for all multiplicities b, origins, and lengths L once A and then the setup index are large enough.

- [x] Transfer the bound to arbitrary lists using the independent comparison.
For the optimizer at speed uₙ → u, the displacement is ⌊uₙN⌋ in old lattice units.  The length bound and Markov’s inequality give the trace estimate.  The upper charge bound and the price lower bound have a common event of positive probability, so h u − D ≤ L for every supporting pair (h,L).  A strict separator of (u,D) from the closed convex attainable set would need a negative price coefficient because the set contains a point (u,a) and the vertical ray above it.  Dividing by the absolute value of that coefficient contradicts the support inequalities.

The [periodic construction](KPZ/Recovery/Rule.lean) uses the minimum corrected cost in a strip.  With a backup cost Z, failure set E, and positive L, the extra payment is at most LT 𝟙_E + Z²/(LT).  Choosing L and then the probability bound on E makes the expected error small.  Translated copies meet at the same random junction.  When a junction lies halfway between layers, the next segment determines the exit site.  This convention gives the step bound and permits the two endpoint corrections to cancel by translation invariance in `Recovery.Link.Fits.mean_le`.

- [x] Apply Lemma 13.2 to the optimizer and prove the support inequalities.
- [x] Construct a periodic rule under explicit tracking and locality bounds.
- [x] Verify those bounds for the rounded width and apply the hypotheses on the two periods.

For [Proposition 8.4](KPZ/Recovery/Sequence.lean), the ratio of target speed to early speed has a limit u along an ultrafilter refining the cofinite filter.  The two prices admit rules of expected costs at most (1+s)β and (C+1)β.  In early period units the speed threshold U(1+s)/(1−s) supplies the support bound.  The later path gives zero price at zero speed.  Hence the limiting target (u,D) belongs to the attainable set.  For a large fixed T the endpoint of the new period has time T and displacement j = ⌊uT⌋ in early units.  The new width jw/T preserves divisibility since (Tn)(jw/T) = j(nw).  The tracking and locality bounds in [the scaled frame](KPZ/Recovery/Frame.lean) include both endpoint neighborhoods.  The same T works on an unbounded set of indices.

## Improvement at a larger period

If improvement fails for a fixed grid, `Sharp.rigid_exists` gives a sequence of second periods for which no grouping by a factor up to D achieves the prescribed saving.  With probability tending to one as the length increases, there are paths with arbitrarily small upper bounds on cost and transverse oscillation per period along this sequence.  The proof applies the excess estimate at the original period to the point-to-point optimizer and changes units.

The proof of `Sharp.omit_flat` covers a nearly straight path by a curve after changing coordinates, then controls negative costs on small collections of intervals.  `Sharp.Link.bounds` locates every vertex between walls.  Averaging the truncated costs over the finite phases gives the same mean at every wall in `Sharp.field_mean`.

For a positive mean truncated cost, the variance estimate along each row makes a row of low average cost rare.  Finite dependence gives a simultaneous bound on the number of such rows along every itinerary of bounded variation without repetitions.  Averaging the remaining costs over phases gives one phase with a positive total cost in `Sharp.high_phase`.

For a sequence from failure of improvement, `Sharp.Rigid.clip` bounds the truncated mean by any positive ζ when the ratio of the lower to upper cutoff magnitudes is sufficiently large.  The proof `Sharp.Rigid.menu` selects the cutoffs so that all primary paths have small upper-tail charges.  The proof `Sharp.Output.Route.mean_le` cancels the boundary corrections for a road assembled from groups of variable length.  `Sharp.Choice.improves` combines these estimates under the path assumptions in `Sharp.Choice.Available`.

The [selected-path estimates](KPZ/SelectedPaths/Rules.lean) use the attainable speed bound and a nonnegative integrable upper bound on the defect.  Under the [penalty assumptions of §14](KPZ/SelectedPaths/Assumptions.lean), one subsequence works for every fixed radius and tolerance.  At a [finite set of dyadic cutoffs](KPZ/SelectedPaths/Levels.lean), the upper and lower truncations of `Sharp.mean` have the same magnitude.  The proof applies to compatible frames with bounded ratio of the cost scales.

The [signed costs](KPZ/SelectedPaths/Arms/Costs.lean) include corrections from both row centers.  With a uniform phase in each column, the [crossings](KPZ/SelectedPaths/Arms/Distribution.lean) have a common law.  [Columns separated by at least 2,000](KPZ/SelectedPaths/Arms/Columns.lean) are independent as arrays of rows.  [Lemma 14.2](KPZ/SelectedPaths/Arms/Indexed.lean) supplies a single deterministic cutoff for all indices and for any finite family of auxiliary variables with a given bound on the sum of first absolute moments.

The independent completions in `Sharp.Packing` keep the original bits on two disjoint strips.  The auxiliary rules have the same mean as the original road.  `Sharp.Transit.gap_step` bounds the change of endpoint corrections across one slot independently of the mesh.  [The replacement construction](KPZ/Sharp/Transit/Available.lean) uses these bounds to supply both paths.  The pricing argument gives the factor 1/4 on one mesh for all sufficiently large penalties.

In [Proposition 8.3](KPZ/Separation/Factors.lean), the constant 4KL permits a first application with K and a second with L.  After the first step the period grows by at most K and the budget drops to β/4.  The stronger initial bound on the inner deficit therefore implies the second bound.  Monotonicity of the deficit on [0,1] gives both outer inequalities.  Iteration gives a factor below any prescribed ρ > 0 with the same penalty threshold.  [Theorem 8.1](KPZ/ShapeSeparation.lean) uses the single step and Proposition 8.4.

## One-point concentration

In a finite box B with N rings, prepending one ring at the starting site increases the optimum by at least one.  Prepending any other ring cannot decrease the optimum.  For the history law, multiplying a word’s mass by its length gives t times the mass of the word without its first letter.  Consequently `t P(M=k) ≤ Cov(N, 1{M>k}) ≤ √(t |B|)/2` for the best score M in B.  This calculation needs one insertion position and no choice of insertion time.

If a maximizing path cannot be realized in the box, it visits a boundary site.  For a total score of at least `n = ⌈vt−h⌉`, split there at score k, capped at n.  Before time `(k+2h)/v`, that prefix reaches the boundary early.  After that time, the suffix exceeds its predicted score by at least h.  The first comparison uses `T d(x/T) ≤ vs−k` whenever `f(x,k) ≤ s ≤ T`, proved by adding a vertical segment to reach T.  This avoids a time grid and a separate edge estimate.  A union bound over the two sites and n+1 scores yields failure probability `O(1/t)` when `2t d(R/(2t)) ≥ (v+3)h` and `h = C√(t log(2t))`.

Power separation with exponent B gives this inequality at radius `⌈2t^(1−κ)⌉` for every `0 < κ < 1/(2B)`.  The finite-box probability bound gives the interval estimate by counting the possible integer heights.  At large times an interval about the mean of radius `t^(κ/2)/(8C)` has probability at most 1/2.  At bounded times the absence of a ring at the origin gives variance at least exp(−t).  This proves [Theorem 16.1](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L3616-L3626) under its stated shape hypothesis.

For a finite product measure, [the resampling estimate](KPZ/Centered/Exponential.lean) uses the sum of the squared upper bounds on single-coordinate increases on a good event.  A clipped affine function of the observable satisfies a variance bound by Efron–Stein.  Iterating at equally spaced thresholds gives exponential decay away from a median.  The second moment controls the change of center to the mean.  Application to the passage scores requires control of the exceptional probability and of the coordinate increases.

## Signed barriers

The observations in the departure neighborhoods of reachable sites determine the revealed region on every coherent completion.  Independence of the remaining clocks and iteration in `Barrier.barrier` bound failure by $p^k+e/(1-p)+e$, where $p$ bounds failure at one step and $e$ bounds exceptions to repair and return.  The five uniform bounds in `Barrier.bound_of_shape` give both repairs.

- [x] Remove the additive error in the barrier tail for every $k\ge 1$.
- [x] Transfer the estimate to real durations and take the minimum over paths.
- [x] Bound the joint exponential moment of $Z^0$ and $|Q^0|$ in Proposition 17.1.
- [x] Exclude fast portions on polynomial scales for all optimizing paths in Lemma 17.2.

The [uniform cone estimate](KPZ/Fields/Cone.lean) bounds the failure probability by $O(\exp(-u^2))$ at error $u t^{0.501}$.  For $m=\lfloor r/100\rfloor$, panels of length at most $m^{1.245}$ have error at most $m^{3/4}$ at $u=m^{0.12}$.  The exceptional probability is $O(\exp(-ck))$ when $k\le n^{0.105}$ and $r\ge n^{0.45}$.  For larger $k$, $\sqrt{k} n^{0.501}\le kr$.  A [fixed pair of endpoints](KPZ/Barrier/Endpoints.lean) with small shape cost and [bounds on savings](KPZ/Barrier/Long.lean) over all prefixes and suffixes give the [integer estimate](KPZ/Barrier/Exponential.lean).

For $n=\lceil t\rceil$, the [finite-volume change of clock law](KPZ/Barrier/Continuous/Compression.lean) bounds the square of the failure probability on the compressed grid by a constant times the original failure probability plus an exponentially small error.  This gives [Lemma 17.4](KPZ/Barrier/Continuous/Theorem.lean).  For each fixed $t$ the [minimum](KPZ/Barrier/Continuous/Minimum.lean) holds almost surely for all finite starting sets and all target sets, including the cap $vt$ among the alternatives.  The [moment estimate](KPZ/EndpointMoments/Theorem.lean) uses the centered estimates to obtain a uniform probability of success on the pressure scale.  It applies for $0.45\le\alpha\le 1/2$ and $|x|\le R(n)/4+8$.

### Polynomial scales

For [Lemma 17.2](KPZ/Avoidance/Theorem.lean), a tangent to the loss on one cone gives a [strict excess](KPZ/Avoidance/Gap.lean) at every speed beyond the larger threshold when the derivatives differ.  If a subpath of length $l$ is too fast, comparison with the enclosing optimal path of duration $D$ gives $cl\le 4D^{2/3}$.  [Iteration](KPZ/Avoidance/Iterate.lean) uses the exponents $(3/4)^j$ and a finite list of intervening speeds.  The proof bounds all positions at deterministic cuts and takes [closures of visit times](KPZ/Avoidance/Visits.lean) to include both sides of jumps.

For [Lemma 17.3](KPZ/Baseline/Theorem.lean), choose the first level whose mean hitting time at $x$ is at least $t$.  Concentration localizes the hitting time within $u\sqrt t$ of $t$ in the small-deviation range.  [Shortening the last segment](KPZ/Baseline/Shorten.lean) uses Lemma 17.2 to keep its new speed inside the cone.  [Shape estimates](KPZ/Baseline/Middle.lean) and [exponential tails](KPZ/Baseline/Large.lean) cover larger $u$.  Integration and centering give $Cp\sqrt t$ for every real $p\ge 1$.

The [box bounds](KPZ/BoxBounds/Maximum.lean) in Lemma 17.5 compare all pairs of endpoints with a finite set of outer pairs.  The [oscillation estimate](KPZ/BoxBounds/Continuity.lean) in Proposition 17.6 bounds the probability on a compact interval by $(2R+3)^2/n$ at a suitable mesh size for each $n$.

[Proposition 17.7](KPZ/SlabGraph/Theorem.lean) uses the [confined graph](KPZ/SlabGraph/Graph.lean) with the zero-score option in each slab.  The later estimate $\beta(s)=O(s^{1/3})$ and the profile lower bound $a_s\ge s^{0.45}$ give a power saving in the [one-slab comparison](KPZ/SlabGraph/Deviation.lean).  [Resampling](KPZ/SlabGraph/Separation.lean) gives the moment bound for every translate.  The variance divided by the number of slabs tends to zero uniformly in that number and the averaging parameter.

### Barrier moments and confined returns

For [Lemma 18.2](KPZ/StripMoments/Theorem.lean) use $n=\lceil t\rceil$ steps of duration $t/n$.  The [change of law](KPZ/StripMoments/Comparison.lean) applies to the exceptional event for the local shape estimates.  Its dependence on the strip location affects the minimum duration.  The [moment constant](KPZ/StripMoments/Norm.lean) depends only on the success probability and the order.  Rounding a real interval inward to lattice sites can lose two units of width.

[Lemma 18.3](KPZ/EnvelopeBoxes/Theorem.lean) includes the exponential moment of the supremum over all real subintervals in a box.  For the [measurability proof](KPZ/EnvelopeBoxes/Supremum.lean), a countable set of cuts includes the boundary at the minimum duration.  Right continuity of the three incoming clocks at each site gives the same supremum almost surely.

For [Lemma 18.4](KPZ/TimeDelay/Theorem.lean), [parabolic bounds](KPZ/TimeDelay/Compare.lean) at durations $s$ and $Ls$ give coefficients $k$ and $K/L$ for $(x-y)^2/s$.  Choosing $L\ge K/k$ leaves an error $C\log^2 N$ in units of $a_s$ for every pair.  Each marginal has its own exceptional set of measure at most $N^{-10}$.  When $\alpha\le 1/3$, the proof uses [landscape convergence](KPZ/Landscape.lean) at fixed scales, a [compact window](KPZ/TimeDelay/Compact.lean), and waiting to compare real times to integers.  When $\alpha>1/3$, the [cone estimate](KPZ/TimeDelay/Cone.lean) absorbs the fluctuation error into the larger envelope.  This proof uses later results in §§33 and 40.

[Proposition 18.5](KPZ/ScaleContact/Theorem.lean) follows from the upper growth of $\beta$ and Lemma 19.7.  The [envelope ratio](KPZ/ScaleContact/Ratio.lean) is at most $C\sqrt{t/s}$.  At any dyadic time with $a_s\le A\beta(s)$ the favorable event gives a return at time $s$ inside a band of radius $R W_s$ with cost at most $-a_s$.

## Pressure

The stopping searches in `PressureBlocks.attach` apply to countable sets of sites and integer times.  If each prescribed starting and finishing connection has probability at least 1/2, their addition reduces the probability of a passage by at most a factor of four, with the thresholds added.

For two nonnegative weights increasing under insertion of rings, `PressureBlocks.cut_product` bounds the expected supremum of the product on a prefix and its suffix by the product of the two expectations on the full history.  Refining a Poisson interval into independent pieces allows a cut inside a unit interval.

Assuming the local exponential moment bound and an upper crossing bound, summation over endpoint cells gives an upper estimate for tilted speed.  Duality then forces a positive exponential weight between a fixed pair of cells.  With a positive tilt the same argument forces a horizontal crossing when the width is small compared with the speed times the duration.  In the first-failure argument, the two stopping searches and a finite cover bound the upper tail of savings for arbitrary integer cuts with one end confined to a width interval.  Under the first-failure hypotheses, `PressureBlocks.Failure.fixed_cells` gives a positive probability of a passage between deterministic cells at any fixed positive fraction of the threshold for every positive integer duration up to half the failure time.

In `PressureBlocks.Failure.impossible`, applying the signed barrier to the fixed cells, reflecting, and concatenating supplies vertical passages at the required durations.  A horizontal crossing adds the desired displacement.  The resulting bound contradicts first failure.  With positive loss at slope 1/4, `PressureBlocks.dyadic_centers` bounds the mean cost at durations s up to 2ⁱ and displacements up to a constant times s times the angular width at i.  The upper bound is a constant times the dyadic envelope at i times `(s/2ⁱ)^α` for `0 < α ≤ 1`.

At near contact `aᵢ ≤ 4 β(2ⁱ)`, the exponential moment at the higher amplitude forces savings between some two cells at a common duration.  Reflection and concatenation give `PressureBlocks.Dyad.Setup.return_saving`, a positive lower bound on the probability of a saving of at least aᵢ at duration `2^(i+J)` for a fixed J.

Two independent histories of duration t give a strict decrease of the expected positive cost per unit time whenever the saving has probability at least p and the second moment has a uniform bound at the saving scale.  Indeed, a saving in the first interval cancels the positive cost in the second up to the saving threshold.  Nonnegative mean cost and the moment bound give a lower bound on this clipped expectation.  At other indices the envelope divided by time drops by at least a quarter.  Applying the two bounds to the sum of the normalized envelope and a shifted expected positive cost gives `PressureBlocks.Dyad.envelope_sublinear`, under positive loss at slope 1/4 and `0 < α ≤ 1/2`.

For durations in a fixed compact range of multiples of 2ⁱ, `Turns.edge` finds a site within η widths below the predicted displacement with mean cost bounded by a constant times the envelope.  Along a sequence witnessing failure of angular contraction, `Turns.Flat.weight_small` bounds every fixed positive exponential moment of the centered crossing weight beyond the predicted displacement plus η widths by a quantity tending to zero.  A positive crossing probability there would give a mean bound and a vanishing probability of inaccessibility.  Tilting at the earlier index contradicts that bound.

Under angular flatness, paths crossing either boundary of a static interval have a negligible contribution by the excess estimate.  On the remaining paths `Turns.Flat.strip` gives mean at least −ε for the centered, scaled, and truncated score, with a uniform second moment of its positive part.  `Turns.Strip.joined` concatenates an outward path and a reflected return with three independent connecting intervals.

The proof of `Turns.turns` uses the positive loss at slope 1/4.  Failure of a uniform angular drop near contacts of the dyadic envelope with β would produce a sequence of increasingly flat angles.  At a fixed larger dyadic scale the expected vertical gain has a positive lower bound in envelope units.  The confined paths give an arbitrarily small upper bound, a contradiction.

The [definition in §17](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L3741-L3769) uses the centered seed score.  The proof of `super_rate` applies to the mean and the logarithm of the uncentered exponential moment.  Both are nonnegative and superadditive.  Subtracting the speed term after dividing by time gives the pressure.  Jensen’s inequality and the single-site Poisson law give its two lower bounds.

Convexity follows by dividing each exponential by its expectation before applying convexity of the exponential.  The pressure vanishes at zero, so its secant slopes from zero are nondecreasing.  This gives uniqueness at every positive level and bounds the growth of the inverse scale `beta`.

For any positive `ε`, summing the free score probabilities with tilt `v(z+ε)` bounds the partition function at `z` by a geometric sum times `exp(t(exp(v(z+ε)) − 1))`.  Taking the limit in time and then in `ε` gives `ψ(z) ≤ exp(vz) − 1 − vz`.  In particular `ψ(z) ≤ (vz)²` for `0 ≤ vz ≤ 1`, so `β(s) ≤ v√s` for `s ≥ 1`.

For `d(x) = v − g(x)`, the width at level `u` is the last point of `[0,1]` with `d(x) ≤ u`.  Convexity gives monotonicity of `W(t) = t width(β(t)/t)` and of `β(t)/W(t)`.  Regular variation of `d` with index two is equivalent to the parabolic limit at the angular width.  Together with regular variation of β at index one third, this would give index two thirds for W.

For the dyadic envelope a in §17, a strict increase in `log aᵢ − α i log 2` implies that aᵢ equals β at that scale.  An angular drop near each such contact bounds the increase before the next scale with a prescribed drop.  Initial power growth and growth on bands starting at those scales give bounded gaps between contacts.  Monotonicity then gives lower power growth of β and contraction of the angular width.  The anti-concentration estimate in §16 gives the initial exponent assuming a bound on the mean deficit by the envelope.  The band estimate follows from the upper and lower road bounds and the price comparisons.  The proof uses the price count on an interval of scales and allows an arbitrarily large ratio between consecutive price scales.  The mean bound follows from `PressureBlocks.mean_bound` under positive loss at slope 1/4.  The proofs of the angular drop and the upper road bound use the same loss hypothesis.  Theorem 8.1 supplies the positive loss.  [The two road bounds](KPZ/Fields/Scales.lean) give the contact and scale estimates.  `RoadLower.panel_estimate` gives an event of probability at least 3/4 on which at least half of the full panels of a confined mesh path have bounded displacement and subinterval savings, under an expected cost bound.  `RoadLower.arch_panels` gives replacement paths with positive probability on the selected scale.  `RoadLower.arch_exchange` bounds the sum of charges at a switch, including a crossing through opposite edges.

For an increasing event a two-point calculation controls the change of law.  A uniform random center for each panel and a second-moment estimate for overlapping spatial windows bound the cost of making replacements more likely.  The grouped price inequality in `RoadLower.group_bound` applies on the full middle period of the parallelogram.  Minimality of the group and the mesh width comparison yield [the lower road price](KPZ/RoadLower/Theorem.lean).

Inside any fixed cone of speed less than one, inaccessible pairs cost an exponentially small error in the mean.  The upper score bound gives a lower bound on the mean cost in terms of the shape deficit.  The planar exchange inequality for pairs gives discrete convexity after adding an exponentially small multiple of the squared displacement.

The local passage bound follows from two estimates.  `WindowTail` controls all pairs in a square of side twice the rounded spatial width.  `PointTail` controls one pair at speed at most 1/2 and shape cost below t^(3/4).  The window estimate implies a doubling inequality for the shape deficit.  The planar comparison then bounds every pair between two cells using four pairs of corners and the costs within each cell.  A weighted sum over cells and interior concentration cover the rest of the cone.

With lower power growth of β and a fixed factor K for which `4 w(t) ≤ w(t/K)` at all large t, nested grids at both ends of the interval give the upper half of `WindowTail` from `PointTail`.  The cell pressure bound supplies the lower half.  The scale hypotheses follow from §17.  The pointwise estimate requires a centered tail bound.

The bridge comparison uses independent bridges of a fixed duration s at each split, taking T to `2(T−s)` and doubling the displacement.  The centered tail for a fixed pair at speed at most 1/2, angular contraction, and lower power growth of β imply a mean bound near the center by induction from s to t at a fixed large ratio t/s.  This gives the window estimate.  Reusing the bridge comparison at small s/t bounds the absolute error of the mean by any fixed positive multiple of the shape cost plus a corresponding multiple of β when the shape cost is below `t^(3/4)`.  This replaces a separate iteration with rounded endpoints.  The relative estimate extends to all slopes below any fixed speed less than one.  For §20, convex secants give the change in the shape cost at a cut under the superlinear growth assumption on the loss.

A large displacement of a stationary optimizer forces a large displacement on a longer interval or an atypical passage cost in one of the two pieces.  Summation over annuli and iteration up to a final rough bound give `P(max |y−x| > C W(t) u^p) ≤ C exp(−u)` for every terminal site x and t,u at least one, with the maximum over all starting sites y attaining the optimum.  This uses the two scale bounds, the centered tail, and superlinear loss.

The optimizer tail and the passage bounds imply a stretched exponential tail for the spatial oscillation on windows of length `D u^q W(t)`.  The optimizing path identity and the exponential moment of the seed maximum give the temporal bound.  This proves the moment estimate at the intrinsic scale for every real p with `1 ≤ p < ∞` under the same scale hypotheses.

In Proposition 37.1, the transition weight from a cell of possible starting sites to an endpoint cell bounds the exponential of the centered score of any path between them.  Splitting a maximizing path at one time cut and integrating over independent intervals bounds the expected weight on the whole interval.  Iteration gives `s ψ(q) ≤ log B` if the expected weights at time `s` sum to at most `B` over endpoint cells.

The upper inequality follows from lower power growth of β, a positive probability of reaching all sites of a cell near the predicted height, and an exponential bound on the range of paths with small deficit.  Prepending an independent interval bounds nearby cells.  The range estimate makes the contribution from distant cells summable.  The resulting factor grows at most linearly in duration, so the logarithmic error is at most `C log(2T)`.

The same logarithmic error follows if the weights decay as `exp(−a|j|ʳ)` outside a polynomial number of cells, for any fixed positive `r`.  At cell size `⌈W(n)⌉`, the near-direction and far-direction bounds in §20 imply the crossing hypothesis.  Those bounds remain open.

## The loss near zero

If the lower power bound for the loss fails, [the price selection](KPZ/Superlinear/Prices.lean) gives contacts between the envelope and β at which p/w(p) changes by a vanishing relative amount over arbitrarily large ratios of prices.  This follows by iterating a fixed improvement of that ratio and using convexity of the loss.  Halving the exponent of the upper envelope gives [bounded gaps between such envelope contacts](KPZ/Superlinear/Contact.lean).

At these scales a row estimate at a larger price forces a [crossing with positive probability](KPZ/Superlinear/Trial.lean) for each fixed integral multiple d of the rounded spatial width.  The cost is at most (d + ε) times the amplitude.  The probability bound is independent of the length of the time slot as a fraction of the scale, once the scale is large enough for that fraction.  [Independent slots](KPZ/Superlinear/Repeat.lean) make the probability of failure geometrically small.  Searching forward from the end of the crossing and backward from the start controls the cost of [waiting at the endpoints](KPZ/Superlinear/Wait.lean).  This gives a short connection with cost at most (d + 3ε) times the amplitude, with arbitrarily small failure probability.

The proof of [superlinear loss](KPZ/Superlinear/Theorem.lean) uses the tilted score with a free endpoint.  The draft connects two fixed endpoints through the site of a favorable vertical crossing.  With the tilted score, the path can stop in the favorable strip.  The tilt pays for the initial displacement to within a quarter of the amplitude.  A return saving of three quarters therefore gives a net gain of half an amplitude.  Disjoint copies of the strip make the probability of missing every saving arbitrarily small.  One initial interval suffices for [all the possible connections](KPZ/Superlinear/Connections.lean).  On the other hand, at the smaller price the tilted speed differs from the speed by at most that price.  The [second moment of the positive vertical cost](KPZ/Superlinear/Deficit.lean) then forces a positive probability of missing the net gain.  These two probability estimates contradict each other.

[Doubling of the loss](KPZ/Fields/LossDoubling.lean) and superlinear growth give the [two power bounds](KPZ/Superlinear/Powers.lean) up to velocity one.  Taking inverse powers at the exact levels d(w(p)) = p gives [both inequalities in (cr-angle)](KPZ/Superlinear/Angular.lean) with a common positive exponent.

The [mean estimate](KPZ/Centered/Classification.lean) classifies a displacement by comparing its velocity with the dyadic angles.  The signed barrier gives an [upper tail estimate](KPZ/Centered/Upper.lean) with an error that decays as a stretched exponential in time.  A second moment bound and the estimates for overlapping intervals give [simultaneous control of all endpoints](KPZ/Centered/Window.lean) in an interval of twice the rounded spatial width.

For any fixed D ≥ 1, the [simultaneous lower bound](KPZ/Centered/Lower.lean) applies to every starting point within D spatial widths and every reachable end, except on a set of probability at most 14D exp(−u).  The reference cost is the mean inside the half-speed cone and vt outside it.

## Averaging across spatial translations

- [x] Prove the modified Poincaré bound for the auxiliary finite product.
- [x] Bound the variance by selecting which block variables to average out.
- [x] Construct finite labels, recover the joint clock law, and bound changes outside the selected path radius.
- [x] Bound the mean-square loss from retaining a selected set of labels.
- [x] Deduce a strict improvement over square-root growth at a fixed scale ratio.

[Armstrong and Bou-Rabee’s proof](vendor/fpp-variance/README.md) gives the logarithmic bound on a product of finite alphabets.  For $D=\sum_i \|f-E_i f\|_1^2$, $A=\sum_i \|f-E_i f\|_2^2$, $k>0$, and positive atom masses at least $a$, [the finite-product estimate](KPZ/Gain/Poincare.lean) reads $\operatorname{Var}(f)\le e^k D+4A/(ak)$.  The logarithmic bound applies if the variance exceeds the first term and $D>0$.  If $D=0$, every martingale increment has zero first absolute moment.  Summing the squared increments gives zero variance.  This step accommodates product measures with missing letters.

The [block selection argument](KPZ/Gain/Selection.lean) replaces the smoothing operator of §17.  Let $w_b$ be nonnegative weights and $V(S)$ the variance after averaging out the labels in $S$.  Minimize $V(S)+2L\sum_{b\in S}w_b$.  Comparison with the empty set bounds the weight of the deleted labels.  Comparison with $S\cup\{b\}$ bounds each remaining squared coordinate norm by $2Lw_b$, by orthogonality.  Conditional averaging contracts the first absolute moments.

For a function of labels and additional independent variables, [the variance lost by hiding a set of coordinates](KPZ/Gain/OneSided.lean) equals the expected square of the positive change on replacing them.  This loss is [subadditive](KPZ/Gain/Projection.lean) over groups of coordinates.  Suppose the sum of the losses over time intervals is at most $A+L\sum_{b\in S}w_b$.  The [product estimate](KPZ/Gain/Estimate.lean) absorbs the second term into half the original variance.  The estimate allows an initial set of labels to be hidden for free in the minimization.  Their approximation error enters $A$.

For fixed $M$, [the mean of $M$ translated costs](KPZ/Gain/Lower.lean) has variance at least $c(β(ns)/β(s))^2$ in units of $β(s)$ once the ratio exceeds a threshold depending on $M$.  Consecutive columns differ by the integer part of the width at $s$.  If the score at zero exceeds $vns+2β(ns)$, the endpoint estimates control the chance that any of the $M$ costs exceeds $-β(ns)$.  Each cost has nonnegative mean.

The [upper growth reduction](KPZ/Gain/Saving.lean) needs loss at most $an+L\sum w_b$ and sum of squared first moments at most $dn$.  The minimum positive atom mass and $L$ can depend on $a$, while the number of translates can also depend on $d$.  Choosing $k$ before $d$ gives variance at most $6an$.  The lower bound then gives $β(ns)\le\sqrt n β(s)/2$ for one fixed $n$ and all large $s$.  [Iteration](KPZ/Gain/Contraction.lean) and the decreasing ratio $β(t)/t$ give a power strictly below one half.

The [square of the expected increase](KPZ/Gain/Hits.lean) on replacing one block is bounded by the product of the probability of an increase and the second moment of its positive part.  Both factors average over the translation before multiplication.  This follows by integrating a quadratic inequality with one scalar parameter for the entire average.

Each [finite label](KPZ/Range/Letters.lean) records which pairs of endpoint bins admit a confined passage above each of finitely many score thresholds.  The modulus of the unrestricted scores controls the error when the old optimum lies inside the block.  Merging rare labels gives a lower bound on every positive atom.  Disintegrating the joint law of the label and the Poisson counts gives a [conditional sample](KPZ/Gain/Decoder.lean) from a label and one independent uniform variable.  The [reconstruction](KPZ/Gain/Assembly.lean) uses the counts of each site from its assigned block.  Reading all sites together retains the chronological order of rings across block boundaries.

The [confinement estimate](KPZ/Range/Theorem.lean) bounds every visited site in terms of the cost of the path and a random error.  The [sparse estimate](KPZ/MarkedRows/Theorem.lean) sums powers of exponentially tailed errors along a sequence of cells, allowing an arbitrarily small multiple of the total variation of the cell indices.  For a [measurably chosen optimizer](KPZ/MarkedRows/Selection.lean) the sum of the radii controls that variation.  Absorbing its contribution gives an expected sum of radii at most a constant times the number of rows.

[Replacing a single label](KPZ/Gain/Active.lean) can increase the cost only inside this radius.  Replacing every auxiliary variable in a row and a subset of the labels costs at most the quantization error if the starting block retains its label, contains the entire radius, and both samples belong to the good set.  The [variance bound](KPZ/Gain/Priced.lean) discards rows with too many expected block hits, then tests the largest second moment in each remaining row.

Let $C n$ bound the sum of the expected radii and $B$ denote a block width in cells.  The [mean total hit count](KPZ/Gain/Frequency.lean) is at most $24 C n$.  For a fixed choice of one block per row and a uniform choice among $M$ translations, the expected number of hits is at most $24(B+C)n/M$.  Padding the finite partition by $nB$ gives at most $48 C n/B$ [boundary failures](KPZ/Gain/Boundary.lean) in expectation.  For each of the original and resampled clock grids, the [rare-event estimate](KPZ/Gain/Failures.lean) contributes at most $ε(1+3C)n$ more.  The event intersects a path chosen using the clocks.  A bound simultaneous over all paths allows both estimates to use the original path.

The [discrepancy estimate](KPZ/Range/Discrepancy.lean) bounds the square of the normalized error from the shape by a constant plus an arbitrarily small multiple of the radius and a power of an exponential mark.  A fourth moment controls the exceptional set at each fixed number of rows.  Thus the [sum of second moments of increases](KPZ/MarkedRows/Changes.lean) is bounded by $an$ plus a multiple of the expected number exceeding a fixed threshold.  The [parameter choices](KPZ/Gain/Parameters.lean) fix the width and alphabet before the number of translates.  Combining these estimates gives [Theorem 18.1](KPZ/Gain/Theorem.lean) with common constants for all three displays.

The [lower bound on equilibrium increments](KPZ/Profiles/Lower.lean) in §20 uses the mean deficit at time $Lt$ for large fixed $L$.  Stationarity and localization force an initial height of order $β(Lt)$ with positive probability in an interval of length $O(W_{Lt})$.  On a partition of that interval into lengths $m$ comparable to $W_t$, the maximal internal oscillation has mean at most $C_p L^{1/p} β(t)$.  Choose $1/p$ below the lower growth exponent for β.  Some grid point must contribute to the large height event.  Stationarity and the triangle inequality bound each grid height in first moment by a fixed multiple of the first absolute moment at $m$.

## Centered estimates and variance

The [slab resampling bound](KPZ/Centered/Resampling.lean) uses the concentration inequality for deletion on the independent time intervals.  A bound on all pairs of sites in a short slab follows by [telescoping the quadrangle inequalities](KPZ/Centered/Bounds.lean) on a mesh.  Applied along a maximizing path, these bounds control the sum of the squared costs of replacing its segments.  At relative cost $r=1+B/β$, the [partition](KPZ/Centered/Split.lean) uses $\lceil r^a\rceil$ slabs for a sufficiently small fixed $a>0$.  Lower growth of β saves a factor $r^{a^2/8}$ in the [induction](KPZ/Centered/Induction.lean), giving exponent $1/2-a^2/8$.  [Uniform estimates](KPZ/Centered/Theorem.lean) retain this exponent on polynomially growing windows.

For every $H>0$, [the probability of a vertical score above $vt+Hβ(t)$](KPZ/HeightMoments/Saving.lean) has a positive lower bound for $t\ge1$.  On a bounded time interval, the proof counts rings at the origin.  At large times it uses the local passage estimate and the gain on a finite number of cells.  Since the mean of either score is at most $vt$, the event with $H=1$ gives the [variance lower bound](KPZ/HeightMoments/Variance.lean).

Under the upper growth bound, the small-tilt estimate and the event with $H=1$ give a [lower bound on the mean deficit](KPZ/HeightMoments/Mean.lean).  For the [integer barrier cost](KPZ/HeightMoments/Exponential.lean), the second moment bounds the quadratic term in an exponential estimate.  Lower growth of β allows subdivision into a fixed number of intervals to control the exponential at twice the tilt by induction.

The real-time cost $Z$ is [the attained minimum of the largest portion cost](KPZ/HeightMoments/Minimum.lean) over returning paths.  The proof compares the supremum over rational cuts and the final time with the supremum for any monotone extension of the accumulated score.  Rounding the cuts [costs at most twice the speed](KPZ/HeightMoments/Approximation.lean).  The resulting [joint exponential estimate](KPZ/HeightMoments/Joint.lean) controls $Z$ and the absolute deviation from $vt$ of any measurable score between the vertical and free scores.  [The upper bounds](KPZ/HeightMoments/Upper.lean) hold for every real $t\ge1$ and every natural moment order.

## Passage fields

The [strong centered estimate](KPZ/EnvelopeMarks/Tail.lean) treats every $1/4<\xi<1/2$.  In [the resampling argument](KPZ/EnvelopeMarks/Resampling.lean), concavity of the power $2\xi$ controls the sum of squares of the slab weights.  The [comparison of $\beta(t)$ with $t^{1/3}$](KPZ/EnvelopeMarks/Growth.lean) gives a negative exponent $(1-4\xi)/3$ in the number of slabs.

For [Lemma 18.9](KPZ/EnvelopeMarks/Theorem.lean), the [exponent comparison](KPZ/EnvelopeMarks/Rates.lean) transfers that estimate to $(1/2-\alpha)/(1-\alpha)<\xi<1/2$.  [One measurable mark](KPZ/EnvelopeMarks/Select.lean) controls all starting sites within $\lceil W_t\rceil$ of the bin center and all displacements in any fixed interior cone.  Integration of the tail bound gives the stated moments for real $p\ge2$.

For [Lemma 19.1](KPZ/SharpMean/Theorem.lean), [one split](KPZ/SharpMean/Step.lean) bounds twice the mean at $(t,x)$ by the mean at $(2t,2x)$ plus an error.  The [sum along this ray](KPZ/SharpMean/Telescope.lean) gives the bound in any fixed interior cone at every real $t\ge1$.  This argument uses the pressure-scale form of Proposition 19.2 and the fixed units from §40.

[Proposition 19.2](KPZ/RealMotion/Fixed.lean) allows $1\le u\le\sqrt t$ on a fixed interval.  The [slab bound](KPZ/RealMotion/Slabs.lean) uses a measurable variable determined by the clocks inside the slab.  Countably many tests and [right limits](KPZ/RealMotion/Closure.lean) give simultaneous bounds at all real cuts.

For [Proposition 19.2 and Lemmas 19.3 and 19.5](KPZ/EnvelopeMotion/Theorem.lean) in the interpolated units, $0<\alpha\le 1/3$.  [Growth of the pressure scale](KPZ/EnvelopeMotion/Ratio.lean) gives one $L$ with $a_t\le\beta(Lt)$ and $W_t\le\operatorname{spatialWidth}(Lt)$ for every $t\ge1$.  Applying the [motion bound](KPZ/Comparison/Motion/Theorem.lean) with horizon $Ln$ and tail parameter $Lu$ covers the excess $\Delta\le\min(a_n,a_{h\vee1})$.  The [perturbation estimate](KPZ/EnvelopeMotion/Estimates.lean) uses $Lh$ and lets both endpoints move.

[Lemma 19.7](KPZ/Response/Unfavorable/Envelope.lean) holds at every real center for all sufficiently large real durations.  The [free-end event](KPZ/Response/Unfavorable/Events.lean) requires strict loss for every path from the prescribed interval.  Subdividing time and applying Harris’s inequality to the [cell deficits](KPZ/Response/Unfavorable/Cell.lean) gives a positive lower probability.  [Interpolation](KPZ/Response/Unfavorable/Interpolated.lean) compares the dyadic envelope with the pressure scale.

The [motion estimate](KPZ/Comparison/Motion/Theorem.lean) controls the intermediate displacements simultaneously over countable time sets.  The [perturbation bound](KPZ/Comparison/Perturb/Theorem.lean) allows both endpoints to move inside a compact window.  The [endpoint hypotheses](KPZ/Intrinsic/Limits.lean) follow from centered tails, lower growth of β, angular contraction, and superlinear loss.

The [interpolated field](KPZ/Intrinsic/Field.lean) uses [Scott Armstrong’s domain](vendor/kpz-directed-landscape/README.md), with coordinates (x,s,y,t) and s < t.  Its value at each grid point of positive duration is the negative truncated cost divided by the amplitude.  Each time coordinate has mesh 1/n and each spatial coordinate has mesh 1/W.  Grid points of nonpositive duration receive value zero.

For the difference of two linear interpolants, [the weight calculation](KPZ/Interpolation/Weights.lean) pairs the two endpoints of each cell by rounding both arguments with the same uniform variable.  Each pair has weight times separation at most the original distance.  There are at most three pairs.  Repeating in four coordinates gives [the increment estimate](KPZ/Interpolation/Increment.lean) with a factor of 81 and the original Hölder exponent α.  When αp > 4 the [grid moment criterion](KPZ/Intrinsic/Moments.lean) gives tightness for local uniform convergence and weakly convergent subsequences.

[Motion at one cut](KPZ/Comparison/Endpoint/Motion.lean) holds for all paths within β of the optimum at the shorter scale.  [The endpoint estimate](KPZ/Comparison/Endpoint/Theorem.lean) controls the difference of two truncated costs even when both endpoints move.  Both use the centered tail estimate and [superlinear loss](KPZ/Superlinear/Theorem.lean).

The [simultaneous estimate](KPZ/Comparison/Shape/Master.lean) gives the shape inequalities of Proposition 19.2 for any prescribed countable set of times, with exceptional probability at most C exp(−r).  The bound allows the spatial logarithm at either endpoint.  The [localization estimate](KPZ/Comparison/Motion/Localization.lean) applies at all cuts in the same set.  Arbitrary clock cuts require an extension beyond countable sets.

At the pressure scale, the [tightness proof](KPZ/Intrinsic/Tightness.lean) takes the exponent α from lower power growth of β and uses the endpoint bound on a compact neighborhood of the observation window.  Following [Armstrong’s proof on compact restrictions](vendor/kpz-directed-landscape/README.md), the [Hölder seminorm bound](KPZ/Intrinsic/Holder.lean) and a moment at one point control the supremum.  For a requested power p, the proof uses the larger of p and 1 + 4/α.  Each of the finitely many small scales uses [a finite sum of vertex bounds](KPZ/Intrinsic/Fixed.lean).  Portmanteau transfers the bound to [each subsequential limit](KPZ/Intrinsic/Theorem.lean).

Every sequence of integer times tending to infinity has a [subsequence](KPZ/Intrinsic/Limits.lean) whose rescaled field laws converge.  Portmanteau gives approximating fields on which the countable estimates hold.  The [limit geometry](KPZ/Geodesics/Theorem.lean) includes the planar inequality, composition with an attained maximum, and continuous geodesics between all time-ordered pairs.  The [free-terminal estimate](KPZ/Geodesics/Free/Coercivity.lean) bounds the field above by a superlinearly decreasing function of the endpoint for each compact set of starts and time gaps bounded away from zero.

Along each convergent subsequence, [the flat fluctuation](KPZ/Geodesics/Free/Theorem.lean) converges in law and all natural moments to the maximum of the limit field over the terminal position.  On a fixed window the maximum is continuous in the field.  The optimizer tail at finite scale and coercivity in the limit remove the window.

[Translation](KPZ/Geodesics/Laws/Translation.lean), [reflection](KPZ/Geodesics/Laws/Reflection.lean), and [time reversal](KPZ/Geodesics/Laws/Reversal.lean) preserve the law of the field.  Reversing a discrete passage changes its terminal convention.  A maximum over three adjacent sites with a unit correction for either neighbor implements the change.  Their rescaled positions coalesce, and the correction tends to zero.

For disjoint time intervals the finite arrays of interior evaluations use disjoint sets of clock increments.  Independence passes to their joint weak limit and then to the [whole slab restrictions](KPZ/Geodesics/Laws/Independence.lean).  The [pressure-scale theorem](KPZ/Geodesics/Laws/Theorem.lean) holds for any two scales comparable to the pressure scales.  The [dyadic maximum and logarithmic interpolation](KPZ/Fields/Interpolated.lean) give precisely the normalization of [Theorem 19.4](KPZ/Intrinsic/FieldLimit.lean) for every sufficiently small positive exponent.

[Proposition 20.1](KPZ/Intrinsic/Stationary.lean) applies the optimizer tail and the two moment bounds to any stationary slope law satisfying Theorem 6.1.  [Theorem 6.1](KPZ/Equilibrium/Theorem.lean) supplies such a law.

The [stationary profile and field](KPZ/Profiles/Sequence.lean) converge jointly on a subsequence to a product measure.  The limiting profile is pinned, centered, and has stationary increments.  The [first absolute moment](KPZ/Profiles/Mean.lean) of an increment of length $b(t)$ has a uniform lower bound proportional to $a(t)$.

[Proposition 20.2](KPZ/Profiles/Theorem.lean) uses a product law for the initial profile and the future field.  Restricting the starting points to a compact interval permits joint convergence of finitely many output values.  Localization controls the error as the interval grows.  The limiting update preserves the law of the profile after subtracting its height at zero.  The stationary current has mean zero and the mean flat current is at most $-c a(h)$.

The [continuous shape estimate](KPZ/Profiles/Shape.lean) uses samples along the same sequence of times for both the field and the deterministic cost.  Integer grid approximation at each endpoint gives the bound simultaneously for all real endpoints at a fixed duration and spatial translate.

For [Theorem 21.1](KPZ/Mixing/Theorem.lean), the sum of the absolute gradient differences over one spatial width is bounded using the two extreme starting rows.  The sum of their differences telescopes.  The [uniform estimate](KPZ/Mixing/Coding.lean) for one edge follows by stationarity.  For intervals of length at most $M$ separated by $D$, choose a time with width $Md$, where $d=(D/M)^{1/(p+2)}$ and $p$ bounds the growth of the localization radius.  The flat observations agree with those computed in boxes of radius $D/4$ outside an exceptional set.  Independence in these boxes gives a mixing bound of $Ck(M/D)^{2η}$ for $k$ functions of interpolated profiles.

## Exposure along a path

The [comparison in §22](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L8019-L8037) uses Poisson association for histories in a finite box.  Splitting at the first ring of each successive site, the proof compares increasing tests of the unobserved rings under a trajectory weight with the same tests on independent clocks.  The weight must vanish off the trajectory and can only increase under deletion of missed rings.

For [Lemma 22.1](KPZ/ObservedPaths/Outside.lean), the exterior data specify a target, a terminal reward, and the two exterior clock histories.  The [restriction of the global optimizer](KPZ/ObservedPaths/Projection.lean) wins the interior problem with the induced entry and exit rewards.  At every cut the [record](KPZ/ObservedPaths/Observation.lean) gives the entry site and the decisions taken up to that time, including stays.  Thus it records every encountered ring.  The [comparison on finite sets of observations](KPZ/ObservedPaths/Testing.lean) extends to the generated σ-algebra.  The resulting [conditional bound](KPZ/ObservedPaths/Theorem.lean) allows the prescribed sets of positions and lower score bound to depend measurably on the exterior and the whole record.  The list of test times is finite and deterministic.

For §23 the exposure estimate applies successively to a chosen itinerary.  With upper and lower growth of β and the local passage estimate, `Response.Exposure.Fresh.avoidance` gives the bound exp(E − c|S|) on avoidance through a set S of panels at total error E.  Under lower growth and the local estimate, `Response.Usable.usable_panels` supplies at least half the panels with bounded saving and displacement on near-optimal paths, except on an event of probability at most exp(−n).  For a family S of local tests of overlap at most D, `Response.Ramp.estimate` bounds the chance of frequent opportunities by 4√(|S|D)/(pn), where p bounds the success probabilities from below.

[Theorem 23.1](KPZ/Offers/Theorem.lean) bounds the probability of a small interval for the maximum over a list of offers.  The list can have polynomial size.  The [diameter bound](KPZ/Offers/Times.lean) compares contenders at every time, including comparisons from before to after a ring.  Combining two separated lists after translating the rewards of one list yields the [bound for the difference of the maxima](KPZ/Offers/Separate.lean).

In `Response.Ramp.separated_paths`, the two near maximizers stay in disjoint spatial intervals throughout a block.  Deleting one interval gives a test for increasing the optimal score.  [Local forcing](KPZ/Response/LocalForcing.lean) gives the positive chance of a gain in §19 for a fixed number of cells.  The proof of `Response.Force.separation` now requires angular contraction, growth of β, and the local passage bound at speed 0.99.  The bound on the chance of a loss in §19 remains open.

[The diameter estimate](KPZ/Response/Diameter.lean) concerns the eligible sites at one cut in the middle third of an interval of length N.  Under the two scale estimates, the centered tail, and superlinear loss, a pair of near maximizers has separation at most C N^(−σ) W(N) at the cut except on an event of probability C N^(−σ).  The admissible cost error is β(N^(1−κ)) with 0 < κ < 1/2.

[Row frequencies](KPZ/Response/CenterDensity.lean) follow from independence on the two parity classes of dyadic indices and a density bound for the changed law at each pair of centers.  The [exceptional mass estimate](KPZ/Response/OpportunityMass.lean) also requires the interval frequencies, bounds for discarded mass in each system, and agreement for all fillings of the fresh holes.

The [local exchange reduction](KPZ/Response/LocalTrials.lean) counts successful radii for a finite list of dyadic shells.  It assumes one-system mass bounds, meeting and diameter estimates on enough radii, local shell bounds uniform over swaps, changes of measure on four rows, and the confinement and matching conclusions for all fillings.  For the conditioning argument, [finite Strassen coupling](vendor/atlas-lean/README.md) and compactness of couplings with fixed marginals give [simultaneous ordering](KPZ/Response/CountableOrder.lean) of countably many continuous natural-valued observations.

For an increasing event of positive probability on selected tiles, [a conditional sample](KPZ/Response/Addition.lean) leaves the other tiles fixed.  The density is bounded by the reciprocal event probability.  Almost surely, every original list of rings is a sublist of the new list, simultaneously for all real intervals and finite spatial boxes.

For [disjoint occurrence](KPZ/Response/ManyRings.lean), the witnesses are regular count arrays whose sum is at most the input.  [The Poisson tail inequality](KPZ/Response/PoissonNBU.lean) allows the [finite sum bound](vendor/lpp/README.md) at every common dyadic refinement.  Compact approximation and outer measure give the inequality for countably many observations.  Induction gives the product bound for a finite family of increasing events.

[Disjoint subwords](KPZ/Response/HistoryBK.lean) lift to regular arrays by refining the time mesh.  Assigning distinct colors to nonmeeting paths gives [a product bound on the whole line](KPZ/Response/ColorPaths.lean) for any condition on the start, end, and score that is increasing in the score.

The [local change on one box](KPZ/Response/LoopChange.lean) forces a loop with gain $Hβ(4t)$ above $vt$ at density cost at most $\exp(LH^q)$.  The [loop estimate](KPZ/Response/LoopGain.lean) gives $q=2$ using Theorem 18.1.

For §27, [disjoint segment witnesses](KPZ/Response/FreeDisjoint.lean) in any two of $J$ translated windows cost at most $J^2p(H)^2$ in probability, where $p(H)$ is the single-window probability.  The [threshold argument](KPZ/Response/BandCondition.lean) uses upper and lower bounds on $p$, separation of the two thresholds, and a bound on a local exceptional set.  It gives a change of measure with a local input test.  The test fails with probability at most $4η$ and guarantees conditional success probability at least one half.  The [bound on all paths](KPZ/Response/BandEstimate.lean) holds at every prescribed countable family of cuts.  The [local construction](KPZ/Response/BandPreparation.lean) chooses a time interval of width at most $t/2$ with the required gain, upper bound, and exclusion of disjoint witnesses in seven translated windows.  The [extension to subboxes](KPZ/Response/BandForcing.lean) excludes disjoint witnesses at the lower threshold.  Splitting the histories at both ends of the overlap proves that two paths above the higher threshold must [use a common ring](KPZ/Response/BandCommon.lean).  The [marked version](KPZ/Response/MarkedChange.lean) indexes cuts by their positions in the ring list.  The change [preserves exterior histories](KPZ/Response/AdditionExterior.lean) even when an endpoint falls inside a unit time interval.

## Inserting extra rings

In §25, [the comparison of finite histories](KPZ/Delay/RingCost.lean) costs at most $e(L+2)^2$ when the relevant part of the history contains at most $L$ letters.  The Poisson weight supplies the factorial ratio.  The first merger determines the site, and the first empty shell determines the radius.  These choices make the output events disjoint.

The [sum over half-integer prices](KPZ/Delay/Midpoint.lean) integrates the response exactly on each unit price interval because the scores are integers.  The [finite comparison](KPZ/Delay/Finite.lean) at duration $n^2$ with shell count of order $\log n$, the common endpoint bound, and transfer to the stationary law give [the lower bound $E H_m^2 ≥ c m/(\log m)^2$](KPZ/Delay/Theorem.lean) for all sufficiently large $m$.  This proves the growth needed for §32.  The [uniform comparison](KPZ/Delay/Uniform/Comparison.lean) controls the additional time after contact.  [Theorem 25.1](KPZ/Delay/Uniform/Theorem.lean) gives monotonicity for all durations, the increment bound $c/\log^2(2+T)$ for $T\ge Kn$ and $1\le d\le W_n$, and the resulting stationary and scale bounds.

## Poisson insertion

For the [clock calculation in §26](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L8995-L9110), a marked ring separates a history into two parts.  The sum over all such marks gives a measure of mass t on pairs of histories.  The finite-word probabilities and integration in the splitting time identify this measure with the integral of the two independent clock laws.  A pathwise sum of changes at successive rings telescopes.  A uniform linear bound on path depth with a random intercept of all finite moments justifies summation over the lattice in `Response.Marks.Controlled.generator`.  For [two ordered lists with arbitrary rewards](KPZ/Response/Experiment.lean), planarity orders the rightmost optimal sites.  Coincidence first occurs when a ring merges optimizers at adjacent sites.  The integral of the two possible merger indicators over time, ring location, and the independent histories equals the final coincidence probability in `Response.Experiment.merger_sum`.  For the second observable, integrating over the price gives half the change in the second moment of the difference of heights when the left list moves one site to the left.  The identity `Response.Experiment.response_sum` represents this quantity as the integral of a nonnegative local term X.  The bound X ≤ 16P² uses P equal to two plus the largest absolute difference of the future flat heights from the height at the marked site within distance two.  The [integrated truncation estimate](KPZ/Response/IntegratedError.lean) allows arbitrary lists supported in $[-n^2,n^2]$ through time $n^2$.  The later exchange argument uses the singleton case on the right.

For positive combined weight, one-sided control R of the gradient at reachable sites gives the two near-optimality bounds with error R+2P.  The prefixes of maximizers stay strictly ordered at every intermediate cut.  Truncating X at level L leaves X unchanged when R+2P ≤ L.  The sum of the truncated weight and the merger indicator is at most 6L² for L ≥ 1.

Under confinement of all optimizers within slack 5L, the exterior data consist of two prefix arrays and one shared suffix array modulo additive constants.  If these data and the interior histories agree after translation, `Response.Experiment.Exterior.weights` gives equality of both truncated weights.  The comparison includes tied prices and windows where an entire prefix array is unreachable.

Under angular contraction, growth of β, the centered tail estimate, and superlinear loss, `Response.Truncation.integrated` bounds the discarded mass by n⁻ᵐ for each fixed m.  The bound holds for durations up to n² and admissible experiments with starting sites between −n² and n² when L exceeds a fixed power of log n.  At one marked cut, `Response.Experiment.cut_mass` bounds the sum over any finite set of sites by 6L².  For each price there is a unique rightmost optimizer.  For each orientation of a first merger the untouched optimizer determines the site.

In §27, at each fixed positive cut t up to n^(1−ε), simultaneous displacement bounds for all near-optimal paths give a bound on the probability of any active site.  Integration and truncation give `Response.Experiment.early_mass` for n ≤ N ≤ n² and gaps of at least W(n)n⁻ᵃ for a sufficiently small positive a.  The result controls the first moment.

For §30, the probability of reaching a kth opportunity with no previous success obeys a geometric bound.  The proof charges failures at opportunity k to first successes there by a bounded change of measure.  Sampling one radius in each block gives an additional error at most exp(−k/4) times the mass when there are at least 3k blocks.  The signed integral bound in `Response.Trials.Tests.bound` uses invariance at previous tests and cancellation at success.  Its application requires those changes of measure for the paired clock histories.

[The product representation](KPZ/Response/UnitCoordinates.lean) uses one array of dyadic counts per site and unit time interval.  [Reconstruction](KPZ/Response/ReadClocks.lean) is jointly measurable in the arrays and the endpoints.  For each fixed interval it recovers the observed history almost surely.  The induced law on all intervals agrees with the original law by equality on finite collections of intervals.

In §27, the [local changes](KPZ/Response/CoarseOutput.lean) force paths above the tested score to pass through a common ring.  The original score $U$, the gain $V$, and the tolerance $b$ bound the new score between $U+V-5b$ and $U+V+4b$.  The upper bound uses cuts in a countable dense set.  For the lower bound a choice within $b$ of the supremum suffices.  Induction gives [all integer conditional moments of the count](KPZ/Response/CoarseMoment.lean), uniformly over finite subfamilies of a countable grid.  Refilling the selected tiles and applying Cauchy–Schwarz gives the [projection estimate](KPZ/Response/CoarseProject.lean).

The [encounter estimate](KPZ/Response/AnnulusTheorem.lean) gives $\mathbb E T_N^2≤n^{2ε}$ for all sufficiently large $n$, uniformly for $n≤N≤n^2$ and admissible experiments with a positive gap.  Cauchy–Schwarz gives the event bound $n^ε\mathbb P(F)^{1/2}$ used in §29.  This proves the part of (enc-mass) for $T_N$ at $p=2$.

The [short-row selection](KPZ/ShortRows/Prepared.lean) uses a common region of the assignment.  Under the stated hypotheses on each candidate box and the two connecting paths, a single disjoint subfamily gives the row estimates for every assignment agreeing there.  The [geometric hypotheses](KPZ/Response/GeometryOriginal.lean) on the original configuration still require probability bounds.  The [randomized change on four rows](KPZ/ShortRows/Theorem.lean) gives bounded output density and a uniform positive chance of success for each prescribed choice on both inputs, conditional on passing the row test.  The conclusion controls the first and last marked contacts, gain, and endpoint positions needed for matching.  The paper’s additional conclusion about all interior points remains open.

For [late encounters](KPZ/Response/LateTheorem.lean), the [two meeting tests](KPZ/Response/LateMeeting.lean) use the same optimizer before and after $5N/12$.  [Swapping path segments](KPZ/Response/LatePrefix.lean) at the meetings contradicts strict preference of both labels.  For $N=n^{1+ζ}$, $0<ζ<1/2$, and sufficiently small radius exponent, the expected combined mass on $(N/2,N]$ is $O(n^{-d})$ for some $d>0$.  For every $ζ>0$ and sufficiently small radius exponent, [the merger mass](KPZ/Response/LateMerger.lean) differs from one by $O(n^{-d})$ for some $d>0$.  This gives the second estimate of (enc-late) for positive separation.

[Passage estimates on a dyadic window](KPZ/Response/ShellTheorem.lean) combine lower and upper estimates on its pieces.  The upper estimate allocates integer displacements among the pieces.  A supporting line to the loss function bounds the cost of rounding at a junction.

The [shell tests](KPZ/Response/ShellZones.lean) intersect the control event with its inverse images under the relevant swaps.  A test at level $j$ encounters at most $1+|j-ℓ|$ swaps through level $ℓ$.  Increasing the tail parameter in proportion to this bound gives simultaneous control of both inputs.  Given the geometric hypotheses of §§28–29, [comparing the scores of the incoming paths](KPZ/Matching/Seed.lean) and the two options $0→1$ and $1→0$ at the central cut gives the offsets for [the four prescribed rows](KPZ/Matching/Rows.lean).  [Comparing close options](KPZ/Matching/AllRows.lean) forces a visit to each prescribed row.  The [incoming](KPZ/Matching/Incoming.lean) and [outgoing](KPZ/Matching/Outgoing.lean) score bounds then locate the visits.  After a [change of four rows](KPZ/Matching/Confined.lean), the close paths for both labels remain in the required intervals.  The [four assignments](KPZ/Matching/Four.lean) and both experiments use the same change.  For almost every pair of histories passing the local, original, and row tests, the [probability of matching](KPZ/Matching/Chance.lean) is at least the probability of winning the short-row trial.  Each winning change works for almost every independent filling that preserves the tests.  The [dyadic form of Proposition 30.3](KPZ/Matching/Theorem.lean) chooses the constants uniformly over a grid.

The [local bounds in §28](KPZ/Response/ShellLocal.lean) use a common modulus for all seven estimates and the short-time displacement bound.  Padding to integer times and comparison with a return to the source give the [initial range estimate](KPZ/Response/HorizonPad.lean) for descent over longer intervals.  Iterating on nested intervals gives [the full trajectory estimates](KPZ/Response/HorizonTheorem.lean) for each field under the swap.

The [price of a path](KPZ/Response/CylinderPrice.lean) can depend on its two endpoints.  Subtracting the highest starting reward from each [finite offer](KPZ/Encounter/Eligible.lean) bounds all prices by zero.  A straight path from a site of highest reward attains at least zero.  After conditioning on the exterior histories, the price is the supremum over exterior extensions.  This gives the [diameter estimate at a prescribed interior cut](KPZ/Encounter/Diameter.lean) without the preliminary history.  A [common measurable exceptional set](KPZ/Encounter/AllCuts.lean) works almost surely for each bulk cut.  [Weighting by encounter mass](KPZ/Encounter/Theorem.lean) gives polynomial control of exceptional choices and two witnesses on the good event.

In the [disjoint occurrence bound](KPZ/Response/CappedBK.lean), adjoining the increasing complement of a score cap on both sides and subtracting its probability keeps the cap on the first independent field.  [Conditioning on the score level](KPZ/Response/CylinderAvoid.lean) bounds the probability of disjoint near maximizers under a diameter bound.  The [separated strip estimate](KPZ/Response/CylinderStrip.lean) uses the cost of a subinterval at its own time scale.  Combining the [cut diameter bound](KPZ/Response/CylinderDiameter.lean) with avoidance proves [meeting on a fixed cylinder](KPZ/Response/CylinderMeeting.lean).  Moving the endpoint of a witness half to the option endpoint and adjoining the opposite option half gives a competing ordinary path.  The motion bound for those paths proves [one-system confinement](KPZ/Encounter/Within.lean).

At the readout time, the two strict inequalities for the offers force the [two optimal prefixes to be disjoint](KPZ/Response/AnnulusSeam.lean).  Along paths that satisfy the motion estimates, each retained scale gives [a pair of witnesses](KPZ/Response/AnnulusDetection.lean) for the preceding count.  The readout time can be added to the countable cut set without changing the events used for the count.  The [second moment of the count](KPZ/Response/AnnulusEvents.lean) grows at most as the square of the number of scales times the fourth power of the largest test radius.

For §30, [exchanging counts in a fixed set of cells](KPZ/Response/PairLaw.lean) preserves the joint law including the marked sites.  [The matching test](KPZ/Response/Matching.lean) makes the product of weights invariant and reverses the sign.  The [paired trial reduction](KPZ/Response/PairedTrials.lean) uses separated blocks of radii.  It requires a bounded density for each change to the four rows and a bound on the weighted mass where the original tests fail or more than one tenth of the opportunities are missing.

For [the paired comparison](KPZ/Response/BulkPair.lean), write $X_i$ for the response and $Y_i$ for the merger weight.  The absolute value of $X_1Y_2-Y_1X_2$ is bounded by $X_1Y_2+Y_1X_2$.  The same changes preserve this sum, whose integral is at most the sum of the two responses since each merger probability is at most one.  Consequently the error is linear in the responses.  With singleton response at most $B$, singleton merger probability at least $1/2$, and relative error $ε≤1/8$, [the absolute bound](KPZ/Response/AbsoluteExchange.lean) is $12εB$.

## The conditional mean

- [x] Deduce the mean test from a bound on mixed price correlations.
- [x] Prove convergence of quadratic variation under the mean test.
- [x] Identify the Gaussian law under the mean test.
- [x] Prove the correlation bound for the Poisson model and strict positivity of its variance rate.

[SmallMixed](KPZ/Brownian/Mean.lean) requires a uniform $o(β(n)^2)$ bound in each window of radius $L W(n)$ for fixed $L$.  The last offer, at the left endpoint of the tested increment, can have any value $s$.  The [right derivative](KPZ/Brownian/Derivative.lean) of the maximum at zero counts equality at every threshold.  Its absolute value is at most one, so the absolute increment dominates the weighted difference quotients.  The two [weighted measures](KPZ/Brownian/Boxes.lean) obtained from the positive and negative parts of the increment agree on lower orthants, hence on the product Borel σ-algebra.  This gives the mean test for any bounded measurable function of the earlier increments.

The [limit of the discrete product](KPZ/Brownian/Limit.lean) uses the fourth moment of the supremum over a fixed compact interval.  Repeated sites after rounding pose no restriction because the list index and the site are separate arguments.  Under the mean test, orthogonality gives linear variance.  Spatial mixing and eighth moments bound covariances of squares, yielding [mean-square convergence of quadratic variation](KPZ/Mixing/Quadratic.lean) on equal subdivisions.

[Gaussianity](KPZ/Mixing/Gaussian.lean) follows from a second subdivision of each interval.  The mean test cancels the linear term in the expansion of the characteristic function.  The quadratic variation gives the quadratic term.  The sum of the remainders tends to zero by the third-moment bound.  This proves the implication used in §31 for the limiting laws.  The equivalence of the two tests on sequences of lattice intervals is a separate assertion.

[Transfer to equilibrium](KPZ/Brownian/Windows.lean) uses the equilibrium window bound at the time whose width equals the desired radius.  Short increments use the same argument at a smaller time and the lower power bound for β.  The [mixed price estimate](KPZ/Response/FromFlatStep.lean) then has error $C(W_n+β(n)^2)n^{-δ}$ under the flat second-moment estimate.

For $V(m)=E H_m^2$, choose $m≤W_n≤2m$.  The lower bound on the first absolute moment gives $β(n)^2≤C V(m)$.  The singleton price estimate gives $V(2m)≤2V(m)+C(m+V(m))m^{-δ}$.  The ratios $1+2^{-k}V(2^k)$ are [bounded](KPZ/Brownian/Dyadic.lean) because the logarithmic increases are summable.  A dyadic length within a factor of two of each width gives $β(n)^2≤C W_n$.  [Approximate additivity](KPZ/Response/ApproximateAdditivity.lean) now gives a polynomial rate of convergence of $V(m)/m$.

## Comparison on expanding windows

For §32, cut a free path at geometric times chosen so the last time equals the prescribed horizon.  A bound on the endpoint at the last cut and iteration of the displacement estimate give a fourth-moment bound on flat oscillations under the scale and centered-tail hypotheses.  Combining this bound with gradient coupling gives `Response.IntrinsicCoding.transfer`.  For sufficiently small δ and a suitable positive b, the L² error on a window of radius `n^b W(n)` is at most `C β(n) n^(−2δ)` when `n^(1+ζ) ≤ N ≤ n²`.  This also uses diffusive moments and width bounds.

For a flat field H and a priced maximum U, write `F(s) = E (U − H(s))²`.  On replacing U by a singleton H(j), the difference of first differences of F equals −2 times the expected product of the price gap and the height increment.  Summation, transfer to equilibrium, and control of the omitted short interval give the mixed correlations.  The reduction `Calibration.StandardLaw.flat_law_of_step` requires the first-difference estimate on expanding windows.

The exchange comparison uses singleton references with right endpoints at distances m through 2m−1.  The responses sum to half the difference between two second moments.  Flat oscillation bounds this difference.  Averaging the exchange inequalities thus avoids a separate bound on the total mass in §32.  The proof `Calibration.StandardLaw.flat_law_of_exchange` assumes the scalar exchange inequality and a common rightmost endpoint with high probability.

A cut before one third of the horizon and the prefix displacement bound reduce the common rightmost endpoint estimate to the singleton meeting estimate of [§23](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L8292-L8307).  The proof uses planarity to pass from the two extremes of the initial window to the intervening sites.  The [meeting and endpoint estimates](KPZ/Intrinsic/Meeting.lean) now follow from Theorem 18.1 and the local passage estimates.  The scalar exchange estimate still requires the paired trials and a bound on $β(t)^2/W_t$.

For `Calibration.StandardLaw.flat_law_of_trials`, the geometric estimate of §30 on logarithmically many blocks gives a relative error in the exchange comparison.  The singleton references and the meeting estimate bound the individual responses and give the absolute error.  [The single-site meeting proof](KPZ/Response/SingletonMeeting.lean) combines the diameter bound with conditional avoidance in disjoint time panels.  For 0 < κ < 1/2 it applies to any deterministic cut in the first third of the interval.  In [the reduction from paired trials](KPZ/Response/ExchangeReduction.lean) the width ratios from the joint limits imply the required upper bound on β and superlinear loss.  [Local exchange gives the paired trials](KPZ/Response/LocalTrials.lean).

The factor $1+β(t)^2/W(t)$ in [the response estimate](KPZ/Response/ReferenceBounds.lean) gives a [variance rate from local exchange](KPZ/Brownian/Exchange.lean) before the width asymptotics are available.  The §25 lower bound rules out rate zero because the error in the variance rate decays as a power.  Comparing the variance at the integer part of the width to $β^2$ gives $W≤Cβ^2$.  This makes the mixed correlations small enough for [the Brownian law](KPZ/Brownian/Positive.lean).  Along each convergent subsequence with Brownian variance $D$ and lattice rate $V$, convergence of the second moment at one gives [the limit $W/β^2→D/V$](KPZ/Brownian/Width.lean).

## Brownian drift

The [optimizer bound](KPZ/Drift/Current.lean) and [moment estimates](KPZ/Drift/Moments.lean) in §33 hold uniformly for deterministic shifts with a fixed Lipschitz bound.  A [Brownian bridge decomposition](KPZ/Drift/Bridge.lean) isolates one Gaussian increment for the [change of drift on an interval](KPZ/Drift/Cameron.lean).  Assuming the mean gain is linear in time, a [sum of second differences](KPZ/Drift/Cubic.lean) gives $A(t)^3≤Ct$ for $0<t≤1$.

- [x] Deduce invariance for each linear drift from bounded intervals.
- [x] Prove additivity in time and identify the drift response.
- [x] Prove the forward and reverse layer laws for exponential last-passage percolation.

For Lemma 33.3 the drift is [a sum of $n$ interval drifts](KPZ/TiltLaw/Ramp.lean) of slope $p/n$ on the intervals $[-in,in]$ for $1≤i≤n$.  Write $R$ for the logarithm of the output density divided by the input density, evaluated under the tilted input.  Both densities have mean one under the original law, so $E e^R=1$.  The [elementary inequality](KPZ/TiltLaw/Entropy.lean) $2ε E|e^R-1| ≤ 4ε^2-E R$ follows by factoring $e^R-1$ into the sum and difference of $e^{R/2}$ and one.  It suffices to bound the mean of $R$.

Each pair of endpoints contributes a difference of currents multiplied by $p/(nD)$.  At either endpoint the [error in the objective](KPZ/TiltLaw/Local.lean) compared to the same linear drift is at most $|p|(r+2r^2)/n$ at distance $r$.  Translation invariance cancels the two comparison means.  The uniform second moment of the optimizer distance gives [a bound of order $1/n$ on $|E R|$](KPZ/TiltLaw/Expected.lean).  This proof omits the covariance calculation between distinct jumps.  On compact output sets, [coercivity for the upper bound $f(x)+|p||x|$](KPZ/TiltLaw/Exhaust.lean) confines the optimizers to a fixed interval on which the drift equals $px$ for all large $n$.

[Independence at a time cut](KPZ/TiltLaw/Slice.lean), [invariance in increments](KPZ/TiltLaw/Invariant.lean), and [composition of maxima](KPZ/TiltLaw/Continue.lean) give additivity of the mean current.  Subtracting the linear function with the same value at one leaves a periodic additive function bounded on the unit interval, hence zero.  For Lemma 33.4, Gaussian tilts give the symmetric part of the current.  [Convex duality](KPZ/Drift/Dual.lean) and the even deterministic cost give the full formula $j(p)=p^2/4$ and the [quadratic limiting cost](KPZ/TiltLaw/Current.lean).  Scaling space by $ℓ=(D/2)^{1/3}$ and dividing height by $ℓ^2$ gives [variance two](KPZ/Drift/Zoom.lean) and preserves the current.

The [spatial coupling](KPZ/Spatial/Theorem.lean) for the normalized kernel retains the clocks in disjoint enlargements of the output intervals and resamples each exterior.  Passage bounds confine the optimal paths for a finite mesh.  Tightness and closedness give a coupling in the limit.  The probability bound for failure is $Ck(M+1)e^{-u}$ for $R≥Cu^p$, uniformly over input shifts with a fixed Lipschitz bound and a bounded range of times.

In §35, disjoint Brownian increments and this coupling give [approximate independence of the observations](KPZ/Jump/Separate.lean).  The Gaussian change of measure gives a [bound on the product of three clipped jump averages](KPZ/Jump/Cycle.lean).  Cauchy–Schwarz bounds the contribution of a failed coupling by the square root of the failure probability times the second moment norm of the density.  Subdivision bounds the [single jump](KPZ/Jump/Single.lean) by comparison with the exponential of $h(p^3-q^3)/24$.  The [gap estimate](KPZ/Jump/Transform.lean) has the same cubic correction.  Both estimates use real exponential moments of clipped variables.

[Proposition 35.2](KPZ/Jump/Gap/Theorem.lean) uses $h=t^{-30}$, a short interval of length $t^{-19}$, and a gap of length $t^{-18}$.  Finite differences give [mixed moment bounds](KPZ/Jump/Moments.lean) at every fixed order for the clipped change and a bounded observable of the output on the right.  A Taylor expansion of the translated Gaussian density gives agreement of the joint laws of the left input and right output modulo a common shift, with error $t^{-N}$ for arbitrary $N$.  The right interval may have length up to any fixed power of $t$.

The [interpolating laws](KPZ/Jump/Move/Slide.lean) satisfy the exterior comparisons in Lemma 35.3.  With $h=u^{-120}$ and gap $u^{-72}$, [the moving-gap estimate](KPZ/Jump/Control/Theorem.lean) bounds the difference between profiles by $u^{-35}$ outside an event of probability at most $10u^{-4N}$ for any fixed positive integer $N$ and all sufficiently large $u$.  The power bound suffices for the comparison.  The sharper logarithmic bound in the lemma remains open.  The [product bound for two near-extremum events](KPZ/Jump/Association/Events.lean) uses opposite monotonicity in independent Brownian increments, followed by integration over the two kernels and the spatial shift.  For bounded shifts with bounded density and with the optimizer in the prescribed interior except on an event of probability at most $u^{-70}$, [the averaged chance of a near extremum](KPZ/Jump/Force/Rate.lean) at a given position is at most $u^{-68}$.  [Uniform control of the two fixed slabs](KPZ/Jump/Fixed/Controls.lean) bounds the [truncation error](KPZ/Jump/Average/Base.lean) at each end of the interpolation.

## Reference process

The [one-cell Burke identity](vendor/lpp/README.md#exponential-layers) gives the law of the two increments from a vertex to its parents.  Taking the difference of the two increments and their minimum inverts the map.  [Pairing the rows](KPZ/Reference/Rows.lean), shifting one by one site, and applying this inverse gives a new profile with the original increment law, independent of all the reverse weights.  At each [time step](KPZ/Reference/Chain.lean) the used layer becomes the reverse layer at index $-1$.  Induction gives [the two exact updates](KPZ/Reference/Evolution.lean), each with centering two per layer.  Vertical translation preserves Lebesgue measure.  The [adjoint identity](KPZ/Reference/Adjoint.lean) also holds as an equality of joint probability laws after pinning at the input.

For $m=n^3$, take $2⌊h n^3/2⌋$ layers.  The [mean centered output](KPZ/Reference/Scale.lean) after division by $2n$ tends to $py+hp^2/4$.  The calculation uses the exact marginal law at a vertex for the change at the origin and the stationary increment law for the change in space.

The input admits an exact coupling.  Write $a=1/2+p/(4n)$.  Take a variance-two Brownian path with drift $p$ and an independent two-sided grid with spacings $E/(4n^2a(1-a))$, where the $E$ are independent exponentials of mean one.  Multiplying the Brownian increments by $2n$ gives [the difference of independent exponentials](KPZ/Reference/Mixture.lean) of rates $1-a$ and $a$.  The [joint law](KPZ/Reference/Clock.lean) follows by conditioning on the grid.  The [strong law](KPZ/Reference/StrongLaw.lean) gives uniform control of the grid error divided by $1+|i|/n^2$.  Continuity gives [convergence along every sequence of sites](KPZ/Reference/TimeChange.lean) with convergent scaled positions.

The [point-to-point kernel](KPZ/Reference/Point.lean) includes the arrival weight and subtracts two per layer.  [Reversing the layers](KPZ/Reference/ReverseLaw.lean), shifting each row, and negating the input identifies the pinned backward pair with a transformation of the forward pair.  [Convergence of the pair on rational coordinates](KPZ/Reference/Joint.lean) suffices for stationarity at all drifts and the pinned adjoint at zero drift.

For the [exponential moment identity](KPZ/Reference/Rains.lean), use rate $a$ on the positive initial increments and $b$ on the other increments.  Write $G$ for the uncentered output after $m$ layers at $j≥0$.  The [change of rates](KPZ/Reference/TiltRows.lean) on sites $1,…,j$ makes both rates equal to $b$ and leaves the exponential moment of a vertical gain.  Each new [vertical increment](KPZ/Reference/Column.lean) has rate $b$ and is independent of the next state on its left.  Hence $E[e^{(b-a)G}]=((1-a)/(1-b))^j(b/a)^{m-j}$.  The proof adapts the boundary calculation in [Emrah, Janjigian, and Seppäläinen, Proposition 2.1](https://arxiv.org/abs/2004.04285).  Comparing the two possible sides of the optimizer bounds the stationary exponential moment by the sum for two choices of rates.

For a weakly convergent subsequence of interpolated fields, the [ATLAS Skorokhod theorem](vendor/atlas-lean/README.md) supplies almost sure convergence.  [Disintegration](KPZ/ReferenceCompact/Skorokhod.lean) lifts the coupled fields to exponential environments.  Evaluating at lattice vertices proves the [point-kernel approximation](KPZ/ReferenceCompact/Approximation.lean) along that sequence for every duration.  The [crossing and concatenation inequalities](KPZ/ReferenceCompact/Support.lean) and [all positive compact moments](KPZ/ReferenceCompact/Supremum.lean) pass to the limit.  The [spatial and temporal symmetries and independence of increments](KPZ/ReferenceCompact/Invariants.lean) give the remaining inputs for quadratic shape.  The [quadratic decay estimate](KPZ/Reference/Coercivity.lean) uses these laws and compact second moments.  A [bounded family of optimizers](KPZ/ReferenceCompact/Corridor.lean) admits a pointwise limit along an ultrafilter.  Optimality of every lattice segment gives [additivity through every cut](KPZ/ReferenceCompact/Chain.lean).

The [closedness argument](KPZ/ReferenceCompact/Closure.lean) extends optimizing chains from countably many pairs to all endpoints.  [Padding on short time intervals](KPZ/ReferenceCompact/Diagonal.lean) gives a quadratic upper bound for displacement.  A lower bound on the value of every segment of a chain then proves [continuity and metric composition](KPZ/ReferenceCompact/Geometry.lean).  The resulting [limit law](KPZ/ReferenceCompact/Theorem.lean) supplies the approximation, geometry, and moments in §34.  The [reference comparison](KPZ/Reference/Law.lean) now requires only the flat point-to-line limit for exponential weights.

The comparison uses the same sequence of scales for the stationary input, output, and flat maximum at a fixed duration.  On [the same Brownian path and exponential grid](KPZ/Reference/InputBound.lean), the larger of the profiles with slopes $p±1$ exceeds the profile at slope $p$ by at least half the absolute scaled distance minus a random constant.  [The change of rates](KPZ/Reference/ExponentialBound.lean) bounds the exponential moment of the scaled stationary output by comparing the expected output at slopes $p-2,p,p+2$.  Thus [the two positive parts](KPZ/Reference/Excess.lean) have uniformly bounded means.  A single start near the limiting maximizer gives the required lower bound.  The [compact maximum argument](KPZ/Reference/Window.lean) and Markov’s inequality give [joint convergence](KPZ/Reference/Convergence.lean) without assuming any moment convergence or a lower bound on the expected point kernel.

[Brownian reflection](KPZ/Jump/Control/Reflection.lean) supplies a bound on the input over long intervals.  The [shared drift estimate](KPZ/Drift/Current.lean) gives localization and integrability for the reference update.  Under the approximation and field hypotheses, its mean current is additive in time.  [Comparison with the parabola](KPZ/Reference/Deviation.lean) bounds the expected absolute error from $tp^2/4$ by $εp^2t+C_εt^{1/3}$ at every $0<ε≤1/2$.  This [identifies the current](KPZ/Reference/Current.lean) without a moment convergence assumption for the stationary outputs.

[Uniform quadratic decay](KPZ/Reference/Coercivity.lean) follows from the shape estimate at fixed times, translation invariance, reversal, metric composition, and compact second moments.  The sum of squared suprema on integer translates of a fixed compact set, weighted by $(1+|j|)^{-2}$, has finite expectation.  Thus the cost of extending a path from $(x,s)$ to $(y,t)$ inside $[-K,K]$ to the fixed times $±(K+1)$ is bounded by a random multiple of $4+|x|+|y|$.  For bounded $x$, the quadratic penalty absorbs this error.

[Flat input](KPZ/Reference/Flat.lean) admits the same comparison with the two tilted profiles.  Only the upper bounds use the Brownian input.  The limit of the normalized centered lattice maximum at $2m$ layers, if it exists, [determines the maximum at all durations](KPZ/Reference/FlatScale.lean).  The ratio $(4m)^{1/3}/(2n)$ tends to $(h/4)^{1/3}$ at $m=⌊hn^3/2⌋$.  This accounts for the coefficient $4^{-1/3}$ without assuming a scaling symmetry of the limiting field.

The [endpoint estimate](KPZ/Modulus/Theorem.lean) takes a child interval of relative length $1/8$ at each split.  The height and width ratios are then $1/2$ and $1/4$.  The quadratic shape estimate gives a contraction for the displacement in units of the child width.  Changing an endpoint at the final cut bounds the decrease of the optimum.  Interchanging endpoints gives the other direction.

For the spatial coupling, [independent copies of the environment](KPZ/ReferenceSpatial/Disjoint.lean) agree with the original on disjoint strips.  [Ordering the paths](KPZ/ReferenceSpatial/Planar.lean) reduces agreement of all the interior point kernels to confinement at the two edges.  [Passing to the limit](KPZ/ReferenceSpatial/Reduction.lean) reduces the coupling to a tail bound for a single diagonal optimizer.  [The reverse maximum formula](KPZ/Reference/Terminal.lean) accounts for the unused departure weight.  [Uniform estimates on the stationary height](KPZ/Reference/DiagonalTail.lean) hold for every duration through $D^3$ at rates within $1/(4D)$ of $1/2$.

At the [first large displacement with a high score](KPZ/ReferenceSpatial/Stopping.lean), an independent terminal walk at one of two rates preserves the score with probability at least one half.  The same estimate in reverse controls the end of the path.  The [confinement bound](KPZ/ReferenceSpatial/Confinement.lean) thus needs a lower bound only on the full diagonal score.  The [lattice point estimate](KPZ/ReferenceSpatial/Floor.lean) supplies this lower bound before passage to the limit.  The [spatial kernel bound](KPZ/ReferenceSpatial/Theorem.lean) follows for any field law with the subsequential approximation.

For a characteristic rate $ρ$ and $0<s≤1/4096$, the [logarithmic transform](KPZ/ReferenceShape/RateChange.lean) separates the characteristic height from the height at rate $ρ±16s$.  The [first-crossing estimate](KPZ/ReferenceShape/FirstCrossing.lean) changes the walk law on the initial segment up to the crossing.  Disjoint crossing times give a uniform bound on each half-line.  Comparing two independent walks on the side opposite the shift [locates the maximizing start](KPZ/ReferenceShape/Optimizer.lean) except on a set of probability at most $5e^{-ms^3}$.

For the [two-sided point estimate](KPZ/ReferenceShape/Point.lean), a second pair of rates $ρ±256s$ bounds the score lost by moving the start.  The reversed maximum chooses a terminal point.  Its position relative to the target determines which of the two starts to use in the crossing inequality.  On the central cone, the probability of a deviation larger than $3000010ms^2$ is at most $24e^{-ms^3}$.  The [two-endpoint increment estimates](KPZ/ReferenceCompact/Movement.lean) give [tightness](KPZ/ReferenceCompact/Tight.lean) by a fifteenth moment bound in four dimensions.

For [quadratic shape](KPZ/ReferenceShape/Theorem.lean), the stationary comparisons at two ends control every output in a lattice interval.  Passing to the limit at rational outputs and using continuity bounds a full row.  Two rows and the first column bound a rectangle by the crossing inequality.  A sum over pairs of grid cells costs a logarithm of each coordinate.  The inequality $\log^2(1+d)≤4(1+d)$ leaves a term linear in the separation $d$, absorbed by an arbitrarily small multiple of $d^2$ plus a constant.

- [x] Pass the pinned identity to the limit under the approximation and field hypotheses.
- [x] Derive uniform quadratic decay and transfer any flat lattice limit under the approximation and field hypotheses.
- [x] Prove the subsequential lattice approximation, crossing, superadditivity, and compact moments.
- [x] Prove the symmetries and independence of disjoint time intervals for a limiting field.
- [x] Prove existence of continuous geodesics and metric composition.
- [x] Construct independent copies on separated windows assuming diagonal confinement and local convergence.
- [x] Deduce diagonal confinement from finite lattice estimates.
- [x] Prove that a shift of the rate forces the maximizing start to the corresponding side with high probability.
- [x] Bound both tails of a point score at the cube-root scale.
- [x] Prove tightness and derive quadratic shape under the approximation, symmetries, and crossing inequality.
- [x] Identify the normalized flat maximum in the reference process.

## From a stationary comparison to flat input

For §36, [composition in law](KPZ/Flat/Composition.lean) retains the initial profile along with the final one.  The [character tests](KPZ/Flat/Tests.lean) allow arbitrary real coefficients with sum zero.  An extra coefficient at the pinned value gives arbitrary tests of the input at rational positions and the output at zero.  The finite-dimensional characteristic functions determine the joint law.

Equality of these laws gives [equality of conditional output distributions](KPZ/Flat/Conditional.lean) for almost every input.  In any such full-measure set and for any $δ>0$ there is [an input satisfying $|f(x)|≤δ(1+|x|)$](KPZ/Flat/SmallBall.lean) for all $x$.  Two independent profiles can be chosen with a common bound outside a compact interval and close throughout the interval.  Their difference divided by $√2$ has [the original Gaussian law](KPZ/Flat/Gaussian.lean).  Coercivity bounds the [change of the maximum](KPZ/Flat/Continuity.lean) by a sample-dependent constant times $δ$.  Reversal and time translation give the [flat maximum law](KPZ/Flat/Transfer.lean) from the reference law once the stationary pair comparison holds.

The [adjoint identity](KPZ/Flat/Cancel.lean) moves a reference step to the left side of the pairing.  The coefficient sum cancels the additive constant introduced by pinning.  [Telescoping](KPZ/Flat/Telescope.lean) at fixed positive times gives an exact equality.  Uniform averages on intervals shrinking to zero recover the value at the specified observation points.  Along the sequence $2^{-3n}$, the expected absolute change at each point is summable, so the [endpoint limit](KPZ/Flat/Endpoints.lean) follows by dominated convergence.  The proof uses only a single output coordinate, which suffices for the flat maximum in Theorem 1.1.

- [x] Transfer equality of the stationary pair laws to flat initial data.
- [x] Deduce the zero-sum test identities from the averaged comparison and the reference adjoint.
- [x] Prove the averaged comparison for one output coordinate.

For a single output and a finite list of input coordinates, [the comparison](KPZ/Jump/Theorem.lean) bounds the error by $Cu^{-134}$ at time step $u^{-120}$, uniformly over past and future durations in a compact subset of $(0,∞)$.  A [mixed difference](KPZ/Jump/Average/Difference.lean) vanishes unless both restricted tests nearly attain their optima in the same gap.  The product of the two moduli bounds the surviving term.  [Summing over positions](KPZ/Jump/Average/Sum.lean) and adding the truncation errors gives the rate.  This argument suffices for the marginal in Theorem 1.1.  Proposition 36.1 states equality of the full operators on $L^2(μ)$.

## From the passage field to real times

For a real base time $r$, the [two adjacent integer times](KPZ/Slabs/Timed.lean) on either side of $Tr$ bound the free score on a common clock sample.  In the field at $n=⌊r⌋$, both time coordinates tend to $T$, the correction to the centering is at most $v/β(r)$, and $β(n)/β(r)$ tends to one.  Both maxima lie in a fixed large window with high probability.  For a bounded continuous test, taking its supremum on the interval between the two bounds gives a continuous function of the bounds.  Applying this to the test and its negative proves [weak convergence for all real times](KPZ/Slabs/Limit.lean) along any sequence with convergent field laws.

[Proposition 37.1](KPZ/Slabs/Pressure.lean) follows from the local passage bound and lower growth of β.  Assume that for each subsequential field law, the maximum at time $T$ has distribution $aT^{1/3}ξ_1$ for one positive $a$ and every $T>0$.  The logarithmic pressure error and GOE right tail give $a^3=3$.  The upper moment bounds imply convergence of moments, including the variance.  Dividing by the standard deviation gives the standardized law of Theorem 33.1.  If the field comparison gives $a^3=D^2/16$, the [Brownian variance rate](KPZ/Slabs/Rate.lean) must equal $4√3$.

## GOE exponential moments

[Le Chen’s exact ratio](vendor/rmt-foundations/RMTFoundations/TracyWidom/TW1SharpRightTail.lean) has denominator exp(−2x^{3/2}/3)/(4√π x^{3/4}).  Taking logarithms and dividing by x√x removes both the prefactor and the relative error.  The proof `GOE.fredholm_log_tail` uses the order-one determinant directly.  The proof `GOE.right_tail` transfers it to any probability measure with that distribution function.

For a probability measure with `log P(X > x) ∼ −(2/3) x√x`, the event `X > q²` gives a lower bound for `log E exp(qX)` with leading term `q³/3`.  For `0 < a < 1`, the upper tail makes `exp((2a/3)(X−1)₊^{3/2})` integrable.  Young’s inequality gives a matching upper bound as `a` increases to one.  This proves the implication used in [§37](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L13175-L13294).  The matrix input `GOE.MatrixLimit` requires convergence of the distribution functions at each real argument.  The limit inherits monotonicity, and Chen’s continuity and endpoint theorems give a probability measure.  Subtraction gives convergence on every bounded interval (a,b], hence weak convergence.  The left-tail trace estimate gives a negative exponential moment.  Together with the right-tail limit this gives all moments and positive variance.  The proof `GOE.MatrixLimit.flat_law` supplies stationary slopes by Theorem 6.1 and centered tails by the slab induction.  It uses `LocalExchange.trials` to obtain paired trials from the geometric assumptions.

If β grows at least as a positive power, the pressure bounds control second moments of the tilted exponentials.  Clipping at a fixed height transfers expectations through weak convergence.  Assuming the upper bound in Proposition 37.1, taking the slab duration to infinity then identifies every subsequential coefficient as ∛3 and gives `n ψ(z/β(n)) → z³`.  Inversion gives `β(un)/β(n) → ∛u`.  The lower inequality in Proposition 37.1 follows from the supremum formula for pressure.

## Prices and covariance

Independent Gumbel perturbations express the logarithm of the sum of exponentials as an expected maximum up to a common additive constant.  The two-group Taylor bound includes a cubic remainder, also when one group is empty.

A finite difference of two perturbed maxima transfers the mixed correlation estimate to the linear term.  Independence cancels the Gaussian increment against the other increments.  The cubic Taylor bound and a bound on the change in curvature give the error in replacing a single increment with the quadratic coefficient held fixed over a block.

Rounding the observation sites and summing the single-increment replacements gives the Gaussian price comparison from mixed correlations, control of block sums of squared increments, and diffusive moment bounds.  Endpoint mixing bounds covariances of bounded Lipschitz functions of separated increments.  Clipping the square and applying this estimate gives a power bound on the variance of the block sum.  Mixed correlations imply approximate additivity of the second moment and hence a variance rate U.  The Gaussian comparison at U and the joint limit at V give the same limiting current.  The GOE upper tail and the pressure asymptotic imply a strict deficit in the flat mean.  Convexity in the Gaussian standard deviation then forces U = V.

Planar exchange bounds the difference between flat and stationary gradients in terms of four passage scores.  Averaging over translations gives an expected difference at most `C β(n)/W(n)`.  The gradients computed from flat data in disjoint clock windows are independent.  For two bounded Lipschitz tests of increments on intervals of length ℓ at separation rℓ, choose a width of order `√r ℓ`.  The coupling and localization errors give a covariance bound of order `r^(−1/4)`.  Consequently `Calibration.StandardLaw.flat_law_of_mixed_prices` needs the mixed price correlations but derives endpoint mixing.

The expected maximum of three shifted coordinates and zero controls the product of their three clipped residuals.  On a cubic grid of prices, a diagonal difference of the maximum bounds indicators of the lower orthants.  Summation cancels the interior terms.  Passing to the limit gives an error of at most `24 H² ε` on the triple product for clipping level `H` and uniform price error `ε`.  Introducing an independent copy bounds the effect of clipping on the covariance of the first coordinate with the squared difference of the other two.  For sixth moments bounded by `K`, the total covariance error is at most `384 H² ε + 128 K/H³`.

With an independent second interval, each realization fixes prices on a finite set of sites.  Keeping the largest price at each repeated site reduces the three-coordinate test to a comparison on that set.  Integrating over the second interval preserves the error bound.  In the units of §39, a price error `C t^(−e) A` and sixth moments at most `K t^(3δ) A⁶` give covariance error at most `(384 C + 128 K) t^(−δ) A³` for `5δ ≤ e`, by taking `H = t^(2δ) A`.

For an anchored initial profile, stationarity and the price comparison on radius `r+D` give a price comparison after evolution on radius `r`.  The error is `3ε + 4(2r+1)δ` if `ε` bounds the initial discrepancy and `δ` bounds the expected loss from restricting initial sites to distance `D` under each law.  Both input bounds remain open.

The comparison at the two ends of a spatial interval uses independent increments on the two outer pieces.  The covariance error for approximate localization follows by Hölder’s inequality from the `L²` error of the gain and `L⁴` errors of the height differences.

The local passage estimate bounds the score from any site of a cell with a penalty proportional to the displacement.  Splitting the interval into halves extends this bound to the farthest visited site on any path.  The estimate requires `β(t) ≤ 0.8 β(2t)` for large t, which follows from regular variation at index one third.

For the pinned Gaussian walk, the covariance with a localized gain stays constant once the cut contains the dependence interval.  A quadratic `L²` localization estimate then makes the covariance at the true gain converge as the radius increases.  The finite-radius error is `O(A³ W/R)` when `W ≤ K A²`.  The estimate still requires the localization bound.  Splitting two consecutive intervals and replacing the endpoint increments gives the doubling estimate at finite radius under the price, moment, and localization hypotheses of `cutCov_double`.

Choosing the radius `⌈n^δ W(n)⌉` for both times n and 2n bounds the truncation error by a constant times `n^(−δ) β(n)³`.  The reduction `Calibration.StandardLaw.flat_law_of_response` uses the resulting doubling estimate.  Its response hypotheses are the Gaussian price comparison, stationarity, the upper width bound, localization for both initial laws, and convergence of the response divided by `β(n)³` to `24/V²`.

For a fixed radius in width units, joint convergence of the normalized gain and Gaussian increment implies convergence of their covariance with the increment squared under the moment and localization bounds.  Letting the radius grow reduces the response asymptotic to the limiting covariances.  At unit radius the Gaussian marginal determines the limit of `V W(n)/β(n)²`.

The continuum calculation uses independent Brownian input with variance rate D and the current formula `j(p) = p²/4`.  At radius k², opposite tilts of size D/k⁴ give the limiting covariance D²/2.  At D = 4√3 this yields the response asymptotic.  `Calibration.StandardLaw.flat_law_of_joint` also derives the upper width bound from the same joint convergence.  The proof of `fixed_scales` includes the limit of `W(t)/t^(2/3)`.

The excursion bound uses lower power growth of β.  For the corresponding exponent η, the infimum of β(s)(t/s)^η over s ≥ t is comparable to β(t) and increases by a factor of at least 2^η on doubling.  This gives the strict increase needed in the dyadic induction independently of the calibration in §37.

The maximal walk inequality follows by summing bounds for increments over dyadic intervals.  The Gaussian walk has the required one-site bounds.  For stationary slopes, `Calibration.StandardLaw.flat_law_of_diffusive` requires the Lᵖ norm of each height at x to be at most `Cₚ√|x|` for every positive integer p.  The width ratio from joint convergence and a moment bound at distances up to one spatial width imply this diffusive estimate.  Together with the local passage estimate and the excursion tails, the diffusive bounds give localization for both laws.

Under the joint limits, the ratio of the spatial width to β has lower power growth.  With angular contraction this implies the superlinear bound for the loss.  The proof `Calibration.StandardLaw.flat_law_of_growth` now uses angular contraction, lower power growth of β, and the centered pointwise tail in place of the local passage and stationary moment assumptions.

The [Gaussian walk coupling](KPZ/GaussianLimits/Steps.lean) uses a Brownian sample of variance $D$ on the mesh $1/W$ and multiplies the increments by $\sqrt{V W/D}$.  The walk has variance $V$ per lattice step for every mesh.  Compact convergence and localization give [joint convergence of current and endpoint increment](KPZ/GaussianLimits/Theorem.lean).  The [pressure calculation](KPZ/Drift/Flat.lean) makes $D=4\sqrt{3}$ common to all subsequences once the normalized flat maximum has the proposed law.

## Fixed coefficient

The [final step in §39](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L13831-L13859) uses the response asymptotic, the doubling bound, and regular variation.  The Lean proof compares the logarithms of the response divided by time on each sequence `m * 2^k`.  The doubling bound makes the errors summable with a geometric bound uniform in the starting integer.  Regular variation makes all the limits equal.  The bound at the starting integer gives convergence through the integers.  Monotonicity of the scale extends convergence to all real times by rounding.

The theorem `fixed_coefficient` assumes these three estimates and convergence in law and moments at the intrinsic scale.  It proves the limit of the response divided by time and the formula for the constant.  The implication `flat_law_of_intrinsic` also assumes the existence of a nondegenerate GOE edge law.  Both statements quantify over a scale and response.  The [proof for the deposition model](KPZ/OnePoint/Coefficient.lean) supplies the estimates from the preceding sections and the [matrix limit](KPZ/GOE/Limit.lean).

The implication `Calibration.SubsequenceLimits.flat_law` specializes the scale to β.  The centered exponential bound gives uniform bounds for even moments of the normalized height.  Weak convergence then gives convergence of every fixed moment, and the GOE right tail precludes zero variance.  The proof still assumes existence of the GOE limit and its right tail, lower power growth and a centered exponential bound, the subsequential laws, the finite-time upper pressure estimate, and the two response estimates.

The shorter reduction `Calibration.StandardLaw.flat_law` uses the GOE law with moments at the standard deviation scale and convergence of standard deviation ratios.  The pressure bound and a positive GOE right tail bound the ratio of the standard deviation to β.  The logarithmic pressure error rules out a subsequential ratio of zero.  Calibration determines the remaining possible limits.  This proof replaces the centered exponential bound and the subsequential-law assumption by the two standard-deviation hypotheses.

In `Calibration.StandardLaw.flat_law_of_local`, the remaining passage estimate concerns starts in a single cell and absolute velocities up to 0.99.  Translation and a union bound add the spatial logarithm from §20.  Beyond that range, the exponential estimate of §4 gives a linear deficit.  These estimates bound the contribution of distant cells.  At times when β increases by a factor of at least two over a factor of 64 in time, the pressure bound forces the standard deviation to exceed a positive multiple of β.  At the other times the ratio of the standard deviation to β increases by the assumed scale ratios.  Together these facts give lower power growth and the logarithmic pressure estimate.

The [reduction of Theorem 1.1](KPZ/Triangle/Limit.lean), `KPZ.Triangle.one_point_of_meeting`, assumes only [multiscale meeting](KPZ/Response/MeetingInput.lean).  This gives [local exchange](KPZ/Encounter/Local.lean) for some $0<ζ<1/2$.  The reference law then identifies the normalized flat maximum through the [averaged comparison](KPZ/Flat/Comparison.lean).

## Point-to-line exponential passage

At rate one the [triangular integral](KPZ/Triangle/Integral.lean) gives the probability that the best path through $2m$ vertices has weight at most $u$.  The [tropical RSK map](KPZ/TriangleRSK/Theorem.lean) processes antidiagonals in order.  It adds the predecessor maximum to each new cell and reflects earlier cells of the same parity about the midpoint of their allowed interval.  These updates preserve volume.  The identity $\max(a,b)+\min(a,b)=a+b$ gives the alternating sum of the transformed layers in the exponent.  The two halves of the [interlacing array](KPZ/Triangle/Split.lean) have the same integral for a fixed middle row.

Write $p_i=(-1)^i L_i$, $q_{i+1}=p_{i+1}+p_i$, and $\phi_i(x)=e^{-x/2}p_i(x)$.  Since $q'_{i+1}=p_i$ and $q_{i+1}(0)=0$, integration over the intervals of interlacing gives a [determinant](KPZ/Schur/Theorem.lean) of $\phi_i(x_j)-\phi_i(2u-x_j)$.  Integrating the square over the ordered middle row yields a [Gram determinant](KPZ/SchurGram/Andreief.lean).  Orthogonality and the [convolution identity](KPZ/Laguerre/Convolution.lean) $(p_i*p_j)(t)=q_{i+j+1}(t)$ on the half-line give the [finite CDF](KPZ/Schur/Formula.lean) $\det(I-M)$, where

$$M_{ij}=\phi_{i+j}(2u)+\phi_{i+j+1}(2u)+\int_{2u}^{\infty}\phi_i(x)\phi_j(x)\,dx,\qquad 0\le i,j<m.$$

At $c=(4m)^{1/3}$ and $u=4m+cs$, reversing both indices and dividing by the mesh $2/c$ gives a [step kernel](KPZ/Laguerre/Mesh.lean).  PaperLib’s Laguerre estimates with parameter zero imply [pointwise convergence and an integrable bound](KPZ/LaguerreEdge/Theorem.lean) for this kernel.  The tail integral vanishes after scaling.  The remaining two terms converge in sum to $\operatorname{Ai}(s+x+y)$.  [Fredholm convergence](KPZ/SchurGram/Theorem.lean) identifies the [flat limit](KPZ/Triangle/Limit.lean) with the GOE law in the paper’s normalization.

## Nested meeting tests

For §29, [packing](KPZ/NestGrid/Theorem.lean) bounds the number of overlapping cylinders on an integer grid.  The [conditional test](KPZ/NestCylinder/Theorem.lean) allows an arbitrary event on exterior tiles.  [Counting failures](KPZ/Response/NestDecay.lean) across scales under conditional bounds and [transferring the estimate](KPZ/Response/NestReduction.lean) to weighted clocks reduce the remaining work to controlling the nested tests.

For a fixed center the [simultaneous bounds](KPZ/Response/NestRegular.lean) control both the old clocks and the conditional probability of bad replacement clocks.  Under these bounds [the two objectives](KPZ/Response/NestPair.lean) each admit connections near the changed sites.  At the [first and last visits](KPZ/NestReplace/Boundary.lean) to the changed sites, the cut includes the incoming and outgoing moves.  If the corresponding outside word is empty, the [cut](KPZ/NestReplace/Trim.lean) leaves a time interval of length zero for it.  This prevents a new clock ring from invalidating that word.

Reconnecting an end costs at most $3K$.  The [upper bound](KPZ/NestReplace/Upper.lean) on the new maximum and this cost allow a [prescribed segment](KPZ/NestReplace/Theorem.lean) outside the replacement interval to survive with slack $L+20K$.  The [finite mesh](KPZ/NestTests/Theorem.lean) detects an old meeting or diameter failure [away from the central time](KPZ/NestTransport/Theorem.lean).  When $20K$ fits in the slack of the larger scale, the [failure persists](KPZ/NestTransport/Retained.lean) after resampling the smaller rectangle.

A [sequence of selected scales](KPZ/Response/NestSequence.lean) converts frequent failures on regular scales to a nested chain.  [The probability bound](KPZ/Response/NestTheorem.lean) excludes such chains outside a set of polynomially small mass.  Regularity and the chain count each cost at most $1/160$ of the scales.  Combining the two types of failure leaves the $1/40$ tolerance in `Shell.MeetingInput`.

## Theorem 1.1

[The proof](KPZ/Theorem.lean) applies the reduction to `Shell.meeting`.  It uses the one-time laws of the infinite-line height at all nonnegative real times.  The [law of large numbers](KPZ/LawOfLargeNumbers.lean) identifies the speed in probability and in $L^1$.  The [matrix model](KPZ/GOE.lean) uses dimension $m+1$ as $m$ runs from zero, with variances two on the diagonal and one off the diagonal.

The [explicit consequences](KPZ/OnePoint/Asymptotics.lean) include the little-o expansion for the mean and the asymptotic equivalence for the variance.  For any real $p≥0$, the square of the absolute $p$-th power is bounded by one plus an even integer power.  The corresponding moment bound and convergence in distribution imply convergence of the absolute moment.

[Theorem 39.1](KPZ/OnePoint/Coefficient.lean) starts with any stationary slope law satisfying `StationarySlopes`, whose [existence](KPZ/Equilibrium/Theorem.lean) was proved in §6.  The variance rate from the Brownian argument supplies the block-variance bound directly.  The Gaussian response limit, the two scale limits, and the limiting height law share the same $V_*$, $κ$, and $a$.  In particular $a^3=κV_*^2/8$.

The 23,612-job build of [the initial theorem](https://github.com/jsmorph/ballistic-kpz-lean/commit/f55600ed16923e0237e464d4823db21a14528176) passed on Lean 4.36.0.  The [audit](Audit.lean) checked 34,062 declarations in 2,360 KPZ modules plus the imported code.  All 1,181 explicit axiom reports, including `KPZ.theorem_1_1`, `KPZ.flat_asymptotics`, and `KPZ.theorem_39_1`, listed only `propext`, `Classical.choice`, and `Quot.sound`.

## The Gaussian tilt in §39

For fixed $t$, the [depth bound](KPZ/ResponseTilt/Depth.lean) gives all exponential moments of the random radius $D$ containing every reachable starting site.  The [finite Gaussian shift](KPZ/ResponseTilt/Shift.lean) on $2R$ increments has density $\exp(p(B_R-B_{-R})/V-Rp^2/V)$.  Conditioning on the clocks allows $R=D$.  The [window estimate](KPZ/ResponseTilt/Window.lean) controls the exponential moments of the maximum absolute walk height up to that radius.

The [second derivative](KPZ/ResponseTilt/Derivative.lean) at zero weights the gain by $((B_R-B_{-R})/V)^2-2R/V$.  A tilt restricted to the first $R$ increments on each side has the same effect on the gain as one restricted to $\min(R,D)$.  This gives an integrable bound for [passage to the limit](KPZ/ResponseTilt/Dominated.lean) in the covariance formula.  The [identity](KPZ/ResponseTilt/Limit.lean) holds at each real $t\ge 0$.  [The height coefficient](KPZ/ResponseTilt/Theorem.lean) uses the limit of the second derivative divided by time at positive integer times.

## Point-source profiles

The [argument with finitely many starting sites in §40](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L13923-L13950) needs equality of the transition laws on individual initial profiles.  For a single endpoint, equality for almost every Brownian input suffices.  The Cameron–Martin formula for one interval permits [finitely many triangular peaks](KPZ/Flat/Tents.lean) of heights $n+d_i$ at distinct sites $z_i$, each with half-width $1/(n+1)$.  Pinning subtracts their value at zero.  The Brownian small-ball argument gives an input within $(1+|x|)/(n+1)$ of this pinned function for which the two conditional laws agree.

After restoring the pin and subtracting $n$, the [maximum converges](KPZ/Flat/PeakLimit.lean) to $\max_i\{d_i+F(z_i,0,0,t)\}$.  The field’s linear upper bound controls all points outside the peaks.  Continuity controls the error inside the peaks.  Setting $d_i=-v_i$ gives the probability that each field value is at most $v_i$, so [the columns have the same law](KPZ/Flat/Sources.lean) on continuous functions.  [Reversal and translation](KPZ/Flat/Rows.lean) give the corresponding law from a single starting point.

The Gaussian covariance determines the [stationary profile limit](KPZ/Profiles/Canonical.lean) for the whole sequence.  Its variance rate $4\sqrt3$ in pressure units gives the factors $12^{1/6}$ for distance and $12^{1/3}$ for height.  For every positive duration, [both point-source profiles](KPZ/PointSource.lean) converge in distribution in $C(\mathbb R)$ to the same law.  The proof compares every subsequential limit with a fixed limit of exponential last passage.  The common law describes one spatial profile at a time.

[The first version](https://github.com/jsmorph/ballistic-kpz-lean/commit/5e9cac3d474224da1e9b4ae241b911adf61c8a4f) used the seed kernel $L$ in the point-source statement.  The [deposition direction](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L7529-L7537) requires $K_{s,t}(i,j)=L_{-t,-s}(j,i)$.  The corrected proof uses [the reversed field](KPZ/Spatial/Layer.lean), whose subsequential limit has the same law by reversal invariance.  This correction affects the extension in §40.  Theorem 1.1 uses flat initial data and the [height reversal identity](KPZ/Height.lean).

The [finite-time proof](KPZ/PointSource/Wedge.lean) starts from zero at one site and $-\infty$ elsewhere and applies the deposition update in every finite box.  The supremum of the results equals the score on reversed histories almost surely, simultaneously for all pairs of sites at each fixed time.  Replacing unreachable values by zero before centering and interpolating gives the profile at time one of the scaled deposition field.

The [fixed-unit limit](KPZ/PointSource/Units.lean) follows from [continuity of dilation](KPZ/Profiles/Rescale.lean) in both parameters and the profile.  It includes the continuous process obtained by adding $y^2$ to the centered and scaled height.  The scales use the same $a$ and $V_*$ as the flat one-point theorem.

- [x] Compare finite sets of starting sites at one endpoint.
- [x] Prove convergence for a single starting site and all endpoints at one time.
- [x] Identify finite events for packed TASEP with simultaneous completion of rectangular targets.
- [x] Use the one-wedge distribution formula to identify the point-source limit.
- [x] Prove the finite-wedge characterization for every subsequential limit of the exponential field.
- [x] Compare the distributions at several output positions for Brownian input.
- [x] Transfer the finite-wedge characterization to the deposition field.
- [x] Identify the limiting flat transition for each subsequential field law.
- [x] Prove joint tightness and convergence of the flat profile with the field along convergent subsequences.
- [x] Identify the flat Airy₁ process.
- [x] Prove uniqueness of the stationary marginal at a fixed slope.
- [x] Bound the probability that three Brownian paths stay ordered up to a tolerance.
- [x] Prove invariance of a pair of coupled Brownian profiles with different drifts.
- [x] Bound increments between those of profiles with large positive and negative drifts.
- [x] Extend the finite-wedge comparison to continuous inputs with localized maxima.
- [x] Exchange a short interval when several tilted inputs use the same field.
- [x] Pass to the endpoints of the exchange interval.
- [x] Reconstruct the field law from joint observations of several tilted inputs.
- [x] Prove uniqueness of the joint field law over starting points and times among subsequential limits.
- [x] Extend joint convergence from integer to real scales.

### Exponential last-passage times and TASEP

Particle $k$ starts at $-k-1$ for $0\le k<N$.  Cell $(m,k)$ records its jump to $m-k$.  [The recurrence](KPZ/Corner/Recurrence.lean) uses the larger of the two predecessor times and the exponential weight at $(m+k-1,m)$ in the reference field.  The first cell uses the weight at $(-1,0)$, which the centered reference kernel excludes.

For a finite down-set $D$, let $p_D(t)$ be the probability that all its cells have finished by time $t$.  Partitioning according to the [last cell](KPZ/Corner/Last.lean) and integrating out [its independent weight](KPZ/Corner/Independent.lean) gives
$p_D'(t)=\sum_{x\in\max D}(p_{D\setminus\{x\}}(t)-p_D(t)).$
The [particle generator](KPZ/Corner/Particle.lean) gives the same equation by summing over the label of the last jump attempt.  Both probabilities start at zero for nonempty $D$.  [Uniqueness](KPZ/Corner/Unique.lean) follows by induction on $D$ with integrating factor $e^{|\max D|t}$.  Taking a [union of rectangles](KPZ/Corner/Rectangle.lean) proves [the joint event identity](KPZ/Corner/Passage.lean).

### Airy₂ process

For $t>0$, mesh $n^{-2}$, and a threshold $b$ at $x$, the [packed event](KPZ/Corner/Packed.lean) has lattice position $d=\lfloor 2n^2 x\rfloor$ and label $K=\lceil(t n^3-d-bn)/2\rceil$.  Its corner has zero-based coordinates $m=K+d-1$ and $k=K-1$.  The [scaled threshold](KPZ/Corner/Scaling.lean) for the passage time, $(2tn^3-2(m+k))/(2n)$, lies in $[b,b+2/n]$ once the indices are positive.

Rounding both coordinates to adjacent even integers and using monotonicity gives [convergence at these endpoints](KPZ/Corner/Moving.lean) in the coupling of the reference field with its limit.  The endpoints depend on the thresholds.  Comparing the events at $b\pm\delta$ and using continuity of the Fredholm series gives [the one-wedge CDF](KPZ/Corner/Limit.lean) without a hypothesis about atoms.

At unit time the [site-dependent translation](KPZ/AiryTwo/Kernel.lean) adds $x^2$ to the height.  The conjugating factors cancel in each [Fredholm minor](KPZ/AiryTwo/Fredholm.lean).  Plancherel’s theorem applied to the vertical contour integral for the Airy function identifies the ordered Gaussian term with the whole-line integral, giving the [two-branch kernel](KPZ/AiryTwo/Branch.lean).  The [ordered finite distributions](KPZ/Profiles/Cdf.lean) determine the unique law on continuous functions.  [Both scalings of the point-source profile](KPZ/PointSource/Airy.lean) converge to that law.

### Several starting peaks

Each peak at lattice position $p$ and height $a$ contributes a starting cell $((c-a+p)/2,(c-a-p)/2)$, where $c$ is the lattice height at zero.  [Reconstruction from occupation counts](KPZ/Corner/Peaks.lean) shows that a cell is a required jump precisely when it lies above one of the starting cells in the product order.  Taking the maximum over the sources commutes with taking the larger predecessor time.  The [last-cell equations](KPZ/Corner/Multiple.lean) therefore hold for their maximum in the same exponential environment.

The [scaled start and end coordinates](KPZ/Corner/Peaks/Space.lean) converge with both layers moving.  The [two rounding errors](KPZ/Corner/Peaks/Time.lean) change the threshold by at most $4/n$.  [Convergence for moving pairs](KPZ/Corner/Translate.lean) and continuity of finite maxima give [the joint CDF for one finite-wedge input](KPZ/Corner/Peaks/Cdf.lean).  The [reference field theorem](KPZ/Corner/Landscape.lean) combines those laws with independent increments and metric composition.  Uniqueness of a law with those properties remains open in this development.

### Deposition transitions

For [several terminal positions](KPZ/Jump/Vector.lean) the Fourier weights on the two profiles sum to zero.  A vertical shift cancels in the product of the two characters.  The [mixed difference](KPZ/Jump/Average/Mixed.lean) vanishes unless at least one past and one future position have competing paths through the same interval.  [Summing over these pairs](KPZ/Jump/Average/Joint.lean) changes the constant in the error bound.  The [comparison](KPZ/Jump/Average/Compare.lean) still costs at most $Cu^{-134}$ per replacement of a time interval of length $u^{-120}$.

The [endpoint argument](KPZ/Transition/Endpoints.lean) gives equality in law of the Brownian input and the full output line.  The [conditional laws](KPZ/Transition/Conditional.lean) therefore agree for almost every input.  [Tents](KPZ/Transition/Wedges.lean) approximate each finite wedge within that set of inputs, and [small Brownian inputs](KPZ/Transition/Flat.lean) approximate zero.  Every [subsequential deposition limit](KPZ/Transition/Deposition.lean) satisfies the same three conditions as the reference field.  Uniqueness still requires control of several inputs evolving through one realization of the field.

### Joint limits along subsequences

The [grid identity](KPZ/FlatProfile/Capture.lean) relates the interpolated maximum over a bounded starting interval to the height at each site.  Localization makes the truncation error vanish on compact intervals of terminal positions.  The [joint limit](KPZ/FlatProfile/Joint.lean) uses one field for both profiles.  The [flat profile](KPZ/FlatProfile/Intrinsic.lean) has the same limit law on every subsequence, so the flat marginal converges along the full sequence.  [Dilation of the field](KPZ/FlatProfile/Dilation.lean) transfers both results to [fixed units](KPZ/FlatProfile/Units.lean).

### Stationary profiles and joint uniqueness

For a stationary input of slope $p$, the [shape estimate](KPZ/Stationary/Parabola.lean) confines every maximizing start near $pt/2$ at long times.  [Comparing ordered starts](KPZ/Stationary/Order.lean) bounds the increments by those from Brownian inputs of slopes $p-δ$ and $p+δ$.  The [finite-dimensional comparison](KPZ/Stationary/Bounds.lean) reverses the sign at negative positions to preserve the order.  Sending $δ$ to zero proves [uniqueness at one slope](KPZ/Stationary/Uniqueness.lean).

For two slopes, the [queue identity](KPZ/Horizon/Lattice.lean) yields an [invariant pair of lattice profiles](KPZ/Horizon/Chain.lean).  A [moving supremum](KPZ/Horizon/Supremum.lean) controls the [upper profile in the scaling limit](KPZ/Horizon/Output.lean).  For the [three-path survival estimate](KPZ/JointLaw/Brownian/Survival.lean), a Vandermonde martingale bounds the contribution from separated terminal positions.  A Gaussian small-gap estimate handles the other terminal positions by iteration over dyadic time intervals.

The [stationary pair](KPZ/Horizon/Stationary.lean) evolves through one reference field.  [Stationary uniqueness](KPZ/Horizon/Theorem.lean) identifies the upper marginal after subtracting its slope.  For any normalized field, comparing the gains at several slopes bounds the location of maximizing starts at the ends of a spatial interval.  Monge inequalities extend the [increment bounds](KPZ/Bracket/Theorem.lean) to the whole interval with failure probability at most $C e^{-r}$ for radius $r$.

For [continuous data with localized maxima](KPZ/Transition/Output.lean), restricting to successive finite subsets of a dense sequence produces a decreasing sequence of joint lower-orthant events.  Their intersection gives the distribution function for the full input.

### Endpoints and reconstruction

The [exchange argument](KPZ/Exchange/Local.lean) tests finitely many tilts of one Brownian path.  The linear terms in the [Fourier expansion](KPZ/Exchange/Character.lean) depend on one transition at a time.  Bounding the quadratic error requires a comparison near the maximizing positions.  The [Brownian estimate](KPZ/JointLaw/Brownian/Combined.lean) allows dependence between the two auxiliary profiles for the final time interval.

The [endpoint limit](KPZ/ExchangeLimit/Endpoints.lean) compares the two orders of intervals of lengths $t$ and $e^{-3n}$.  With summable failure probabilities, the longer evolution uses starts inside $[-e^n,e^n]$.  On that interval the [short evolution](KPZ/ExchangeLimit/Window.lean) changes heights by a quantity tending to zero.

The [separation estimate](KPZ/JointLaw/Theorem.lean) applies the Brownian bounds at a grid of possible maximizing positions.  The two stationary profiles control the increments on the left of the short interval.  Reversal gives the bounds on the right.  On the good event, the [comparison](KPZ/Exchange/Step.lean) uses the larger drift for all the inputs.  On the exceptional event, equality of the individual transition laws cancels the linear terms.  The remaining error is uniformly $o(r)$ for a step of duration $r$, so [telescoping](KPZ/Exchange/Theorem.lean) gives equality at any two interior splits of the same duration.

To [isolate starting points](KPZ/Reconstruction/Isolate.lean) $x_i$, assign height $-n x_j^2$ to every $x_j$ and tilt the $i$th input by $2n x_i$.  After subtracting $n x_i^2$, the penalty for $x_j$ is $n(x_j-x_i)^2$.  The joint output law thus determines each sheet.  [Independence and metric composition](KPZ/Reconstruction/Theorem.lean) recover all joint field evaluations by partitioning time at their endpoints.

### The flat Airy₁ process

The maximum over the [finite grid](KPZ/AiryOne/Reflection/Grid.lean) of spacing $1/(n+1)$ in $[-n-1,n+1]$ never exceeds the flat supremum.  If the supremum exceeds a threshold, continuity gives a grid point exceeding that threshold for every large $n$.  This gives [convergence of the joint distribution functions](KPZ/AiryOne/Flat.lean) at every threshold.

For a positive starting height $z$, the [stopped exponential](KPZ/AiryOne/Reflection/Transform.lean) tends to $e^{-\lambda z}$ on the Airy contour.  An [overshoot](KPZ/AiryOne/Reflection/Overshoot.lean) of size $\delta$ requires a Gaussian increment at most $-\delta$.  A [uniform bound on the hitting kernel](KPZ/AiryOne/Reflection/Theorem.lean) permits integration in the common height.  Pairing $z$ and $-z$ [cancels the double-hit term](KPZ/AiryOne/Pairing.lean).  Plancherel’s theorem evaluates the [remaining convolution](KPZ/AiryOne/Convolution.lean).

Conjugating the extended kernel by $e^{iu}$, where $i$ is the site index and $u$ the height, bounds the ordered heat term on each threshold ray.  [Dominated convergence](KPZ/AiryOne/Fredholm.lean) and the [change of height variable](KPZ/AiryOne/Fredholm/Dilation.lean) identify the [unique continuous process law](KPZ/AiryOne/Law.lean).  With $d=2^{1/3}$, the flat supremum has law $d\mathcal A_1(y/d^2)$.

### The joint limit at real scales

For any real scale, [clock monotonicity](KPZ/FlatProfile/Rounding.lean) bounds the two physical profiles by the profiles at the adjacent integer times.  In a [joint subsequential limit](KPZ/FlatProfile/Sandwich.lean) both bounds are the same functions of the same field.  The [real-time limit](KPZ/FlatProfile/RealTime.lean) holds for the physical point source and the interpolated row.  [Theorem 40.1](KPZ/JointLimit.lean) specifies the two marginal laws and their coupling through the field.  Its fixed-unit corollary uses the constants in [Theorem 39.1](KPZ/OnePoint/Coefficient.lean).

On a compact set of ordered time pairs, the time gaps have a positive minimum.  A [joint reachability bound](KPZ/Landscape/Reach.lean) controls all interpolation corners of the field and all lattice points of the point-source profile over a compact interval.  It applies to every spatial scale $W(t)=o(t)$.

### Verification plan for the joint limit

The [draft, §40](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L13860-L14010) requires convergence of the whole field on compact sets with $s<t$.  The [two Lean theorems](KPZ/JointLimit.lean) take both limiting profiles from one realization of the field.  At [4585fdc](https://github.com/jsmorph/ballistic-kpz-lean/tree/4585fdc3afbc2dea30367ba32f85220b0119723f) both passed [kernel replay](Replay.lean) with `propext`, `Classical.choice`, and `Quot.sound`.

- [x] Trace convergence along the full sequence.  [Subsequence extraction](KPZ/Transition/Deposition.lean) gives agreement for finite initial data.  [Reconstruction](KPZ/Reconstruction/Theorem.lean) and [uniqueness](KPZ/Landscape/Unique.lean) identify every limit.  [Real scales](KPZ/FlatProfile/RealTime.lean) use the same law.
- [ ] Check the [common clocks](KPZ/Intervals/Process.lean) at every integer cut against the [point-source kernel](KPZ/PointSource/Wedge.lean).  In [the interpolated field](KPZ/FlatProfile/RealGrid.lean), the reverse passage problem has coordinates $(y,-t,x,-s)$.  Check centering after the zero convention and the [reachability bound](KPZ/Landscape/Reach.lean) on compact sets.
- [ ] Expand the joint statement in the compact-open topology of [continuous fields](vendor/kpz-directed-landscape/KPZDirectedLandscape/Frozen/Defs/Field.lean) and two continuous profiles.  Check the [flat maximum](KPZ/Profiles/Transfer.lean), the point-source row plus $y^2$, and the [Airy₁](KPZ/AiryOne/Law.lean) and [Airy₂](KPZ/PointSource/Airy.lean) conventions.  Verify that $c=4^{1/3}a$ and $b=2c^2/V_*$ give the same law as the intrinsic units.
- [ ] Compare the [finite-wedge characterization](vendor/kpz-directed-landscape/KPZDirectedLandscape/Frozen/Defs/IsDLLaw.lean) with [Dauvergne and Zhang, Theorem 1.3](https://arxiv.org/pdf/2412.13032v3#page=5).  Check the distribution formula for rational wedges, independence on disjoint intervals, order under composition, and addition of a constant.  Single wedges recover values at rational coordinates.  Continuity determines the field.
- [ ] Compare this identification with the [Airy-sheet definition of Dauvergne, Ortmann, and Virág](https://arxiv.org/pdf/1812.00309#page=5).  [Geometry](KPZ/Geodesics/Theorem.lean) gives an attained maximum and [slab independence](KPZ/Reconstruction/Sheets.lean) allows adjacent intervals.  The remaining comparison concerns the law of the whole sheet at a fixed time gap.

`JointLimit.unique` proves uniqueness among joint limits by convergence of the [exponential reference fields](KPZ/ReferenceCompact/Model.lean).  A theorem equating the finite-wedge and Airy-sheet definitions would have a different statement.

## Lattice tests and the jump identity

- [x] Establish the two equivalences in Propositions 20.3 and 31.1 before using Theorem 32.1.
- [x] Prove the jump identity at real slopes and bound the error at every Taylor order.

The [transfer to subsequential limits](KPZ/StationaryTests/Transfer.lean) identifies the lattice normalizer through the first absolute moment of the limiting profile.  At a fixed intrinsic limit, the separation test factors the joint characteristic function of increments on disjoint intervals.  Refining at their endpoints handles overlapping earlier intervals in the mean test.  The [spatial martingale condition](KPZ/StationaryTests/Martingale.lean) uses the filtration of increments from the left endpoint of each bounded interval.  [Both tests and the martingale condition](KPZ/StationaryTests/Theorem.lean) are equivalent for any stationary slope law.

In [§§33–35 of the draft](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L12559-L12587), the change of scale $\ell=(D/2)^{1/3}$ sets the variance rate to two.  The two forward transitions use the deposition field and the exponential reference field.  The joint limit identifies their laws.  The [three-jump calculation](KPZ/ThreeJump/Cycle.lean) gives a product of one for the three exponential moments around a cycle of drift values.  The logarithm is therefore a difference of potentials.  Jensen’s inequality in the two directions and continuity of the mean give derivative $hp^2/8$ at slope $p$.  The [real exponential moment](KPZ/ThreeJump/Limit.lean) equals $\exp(h(p^3-q^3)/24)$.  A [uniform remainder bound](KPZ/ThreeJump/Expansion.lean) gives the [formal identity in Lemma 35.1](KPZ/ThreeJump/Formal.lean).

Integrating the vertical offset against Lebesgue measure gives a [stationary measure](KPZ/Unpinned/Lift.lean) on unpinned profiles.  The [reverse minimum and adjoint](KPZ/Unpinned/Theorem.lean) describe time reversal on this measure.  The [reverse jump identity](KPZ/Unpinned/Current.lean) uses the signed reverse gain.

For the two drift parameters on either side of the origin, [the derivative estimates](KPZ/CurrentDerivatives/Theorem.lean) cover every current moment in both time directions.  At time $h$ the order-$k$ derivative of the $m$th moment is bounded by $C h^{(m+k)/3}$ for bounded drifts and times.  Restricting the optimization to radius $R h^{2/3}$ incurs an error bounded by the same expression times $\exp(-cR^c)$.  [Convergence of the derivatives](KPZ/CurrentDerivatives/Convergence.lean) follows by summing the differences between successive windows.

[Lemma 34.1 and Proposition 36.1](KPZ/Unpinned/Comparison.lean) now take arbitrary convergent subsequences.  The [operator comparison](KPZ/Unpinned/Equality.lean) uses equality of the transition laws on Brownian inputs.  [Proposition 35.2 and Lemma 35.3](KPZ/GapMove/Theorem.lean) give errors bounded by any prescribed power of $h$ on intervals growing at any prescribed polynomial rate.  The estimate holds for every version of each conditional input kernel.  For $g=h^{3/5}$ the uniform spatial error is at most $3\sqrt g\log^2(1/h)$ outside the exceptional event.

## Spatial limits in Theorems 32.1 and 33.1

- [x] Prove the stationary process limit, the two lattice tests, and convergence of mixed moments.
- [x] Identify $V_*$ and $\chi$ from the two limits in §33 and recover the coefficient in Remark 36.2.

The [stationary limit](KPZ/StationaryLimit/Theorem.lean) uses the variance rate in the fixed-unit theorem.  Its proof gives a common two-sided Brownian law for all stationary slope laws.  [Mixed moments](KPZ/StationaryLimit/Moments.lean) converge for both the interpolated profile and the values at rounded lattice points.  The Gaussian absolute moment gives $c_m/\sqrt m\to\sqrt{2V_*/\pi}$.

The [loss coefficient](KPZ/RegularLoss/Coefficient.lean) follows from convergence at the intrinsic angular width, regular variation, and the fixed spatial scale.  The two-sided limit is $\chi=\lim_{z\to 0}d(z)/z^2=1/(2\kappa)$.  [Theorem 33.1](KPZ/RegularLoss/Standard.lean) then gives $a^3=V_*^2/(16\chi)$.  These proofs use later scale identifications.  The proof of Theorem 1.1 uses the earlier Brownian characterization.

## Fixed units for the flat marginal

[Uniqueness of the height coefficient](KPZ/OnePoint/Units.lean) follows from convergence of the standard deviation divided by $t^{1/3}$ and the positive variance of the GOE law.  For two stationary slope laws, Theorem 39.1 gives the same limit $P_*$ of $\beta(t)^3/t$.  Comparing the limits of the spatial width divided by $t^{2/3}$ then gives the same positive variance rate $V_*$, hence the same response rate $\kappa$.

The [fixed units in §40](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L13996-L14010) satisfy $c^3=\kappa V_*^2/2$, $b=2c^2/V_*$, and $a=c/4^{1/3}$.  Both $12^{1/3}\beta(t)$ and $ct^{1/3}$ give the limiting flat height $4^{-1/3}\xi_1$ after centering, with all fixed moments.  At integer scales, [joint convergence](KPZ/Landscape.lean) and [the change of units](KPZ/FlatProfile/Units.lean) give the same limiting field and profiles.

## The process version of Theorem 1.1

The [right limits](KPZ/ClockPath/Right.lean) of finite-box histories at rational times give a jointly measurable version on the interval probability space.  Each box attains a shortest prefix among rational times larger than a given real time.  For each deterministic time, the probability of a ring before a nearby later cut tends to zero with the length of the interval.  This proves agreement with the original marginal.  [Independence of the site processes](KPZ/ClockPath/Independence.lean) follows from grouping the dyadic clock counts by site.  [Increments](KPZ/ClockPath/Counts.lean) have Poisson law of mean equal to elapsed time and satisfy Mathlib’s `HasIndepIncrements`.

[Sparsity](KPZ/ClockPath/Simple.lean) on sufficiently fine dyadic meshes excludes simultaneous rings.  The depth at an integer horizon bounds the depth at every earlier time, including left limits.  Thus one finite box suffices to compute the height at a given site throughout a bounded time interval.  The [update rule](KPZ/ClockPath/Dynamics.lean) then follows from the finite evolution.  The [strong law](KPZ/ClockPath/StrongLaw.lean) uses summability of $\mathbb E|H_i(n)/n-v|^3=O(n^{-2})$ and monotonicity between successive integers.

Translation invariance transfers [Theorem 1.1](KPZ/ClockPath/Theorem.lean) to any deterministic choice of site at each time.  The [integer-threshold formula](KPZ/OnePoint/Distribution.lean) uses continuity of the GOE distribution at every threshold.  The [standard deviation normalization](KPZ/OnePoint/Deviation.lean) follows by taking square roots of the variance limit and rescaling.

The extended build passed 23,660 jobs.  The audit found 34,316 declarations in 2,384 KPZ modules.  All 1,224 explicit reports listed the same three axioms.

## Clock reconstruction and pathwise uniqueness

The [first disagreement](KPZ/ClockPath/Uniqueness.lean) between two right-continuous solutions at a site must occur at a ring.  At least one neighbor disagreed earlier.  Iteration gives paths of unbounded depth by the next integer time, contradicting the almost-sure depth bound.  The argument is simultaneous in all sites, times, and proposed solutions.

For any [family of independent rate-one Poisson processes](KPZ/ClockPath/Poisson.lean), sorting a finite list of observation times and summing the independent increments determines the joint law of the counts.  [Reconstruction](KPZ/ClockPath/Reconstruct.lean) reads each dyadic bin from the differences of counts at its endpoints.  An independent past supplies the negative-time bins of the two-sided process.  Histories after zero use only bins at nonnegative times.  Agreement at rational times and right continuity recover all the counts on a single event of probability one.

The [solution](KPZ/ClockPath/Solution.lean) is measurable as a function of the count record.  Every process obeying the update rule on that space agrees with it simultaneously at all sites and times almost surely.  The [one-point limit](KPZ/ClockPath/General.lean) uses one pair of constants for all such probability spaces and every deterministic choice of the observation site at each time.

Stopping the count record at $t$ leaves each finite-box history at $t$ unchanged.  Right continuity gives a short interval on which all counts in the box are constant.  The [stopped solution](KPZ/ClockPath/Adapted.lean) is adapted to the natural filtration of the site counts and agrees with the original solution at all times on one event of probability one.

## Clean checkout of Theorem 1.1

I cloned [4585fdc](https://github.com/jsmorph/ballistic-kpz-lean/tree/4585fdc3afbc2dea30367ba32f85220b0119723f) from GitHub into an empty directory on spark2.  I checked all nine revisions against the [Lake manifest](lake-manifest.json) and the imported files against the [source register](SOURCES.md).  `lake exe cache get` unpacked 9,116 cached dependency files.  The checkout started with no project build products.

`lake build KPZ.Theorem KPZ.ClockPath.General` passed 23,541 jobs without warnings in 34 minutes 22 seconds on four cores.  Lean imported 2,632 repository modules for [Theorem 1.1](KPZ/Theorem.lean) and 14 more for [arbitrary Poisson clocks](KPZ/ClockPath/General.lean).  These targets exclude §40 and the second row of Proposition 3.1.

The [separate statement](verification/StatementCheck.lean) imports only Mathlib.  It specifies the Poisson increments, right continuity, flat initial heights, update at a ring, and Gaussian matrix law.  The [proof](verification/ProveStatement.lean) imports that statement and the clock model.  Lean checked existence of the clocks, almost sure pathwise uniqueness, the speed limit, convergence in law, integrability and convergence of moments, and the mean and variance asymptotics.

I ran a copy of the [replay program](Replay.lean) with `KPZ.Theorem` as the import and `KPZ.theorem_1_1` as the sole target.  The kernel checked 107,191 declarations from 4,771 modules in 6 minutes 24 seconds on one core.  This includes 26,722 declarations from 2,270 KPZ modules.  The proof uses `propext`, `Classical.choice`, and `Quot.sound`.

After the focused build, `lake build` completed 25,476 jobs.  The [audit](Audit.lean) checked 39,221 declarations in 2,848 project modules and the imports from all seven libraries under `vendor/`.  All 1,517 explicit axiom reports matched the earlier run.  [Replay](Replay.lean) checked 118,563 declarations for 116 results in 7 minutes 40 seconds.  Its log matched the earlier run byte for byte.

`lake env leanchecker --fresh KPZ.ClockPath.General` replayed the clock model and its imports in 24 minutes 33 seconds on one core.  The default kernel also accepted a LeanExport file with proofs of clock existence and the flat law stated in Mathlib terms, six project theorems including Theorem 1.1, and their dependencies.  I checked that the file contained all eight proof terms and exactly the three permitted axioms.

### Exports at `4585fdc`

I split the 116 [replay targets](https://github.com/jsmorph/ballistic-kpz-lean/blob/4585fdc3afbc2dea30367ba32f85220b0119723f/Replay.lean#L6-L46) at `4585fdc` into two groups to compare the first 114 proofs with the preceding revision.  The first file matched the export from [1bd8772](https://github.com/jsmorph/ballistic-kpz-lean/commit/1bd877236f2acd0fdd62c8635266cd92a97201ca) byte for byte.  The second contains the two [observation results in §22](KPZ/ObservedPaths/Outside.lean).  The two files share dependencies, so their declaration counts overlap.

| Targets | SHA-256 of the LeanExport file |
| --- | --- |
| First 114, including Theorems 1.1 and 40.1 | `f9746024472a7ddc1aff99496db6125908fde6d6ba89302c5a5d92a58aa8474a` |
| Last two | `155ad75837ae5d2ae8c80208629eccadfe91cd874777c562331d34c364b64811` |

I checked that each exported theorem has a proof term.  Lean’s default kernel accepted both files.  Nanoda 0.4.17 checked 46,113 declarations in the §22 file without errors and printed the three permitted axioms.

## Verification of the combined proof

I checked the [proofs of §§5, 14, 23, and 26](https://github.com/jsmorph/ballistic-kpz-lean/tree/de6f8ef584908ad0b9645ba54c7619dfa32c3293) with the [separate statement and proof](https://github.com/jsmorph/ballistic-kpz-lean/tree/94fa24f5fce1753965addbfe7dbf992e064d71a4/verification).  The incremental build in a separate checkout passed 25,624 jobs.  The [axiom audit](Audit.lean) checked 40,089 declarations in 2,922 KPZ modules and produced 1,539 explicit reports.  [Kernel replay](Replay.lean) checked 119,287 declarations for 129 results in 4 minutes 23 seconds, including Theorems 1.1 and 40.1 and Corollary 40.2.

The proof of Theorem 1.1 uses the [two-list comparison](KPZ/Response/Prizes.lean#L127-L133) with a single site on the right.  Following constants in types and values from `KPZ.theorem_1_1` gives 107,201 declarations in 4,771 modules.  Of these, 26,732 declarations come from 2,270 KPZ modules.  The [counts for imported libraries](SOURCES.md#adapted-and-imported-lean-code) agree with the earlier proof.

`leanchecker --fresh` replayed `KPZ`, `ProveStatement`, and their imports in an empty environment.  The check took 26 minutes 8 seconds.

### Independent checks of the exported proofs

The [129 replay targets](Replay.lean#L6-L52) and [two verification theorems](verification/ProveStatement.lean) share a single LeanExport file.  I checked that all 131 proofs occur in the file and that its only axioms are `propext`, `Classical.choice`, and `Quot.sound`.  Lean’s default kernel accepted the export in 11 minutes 5 seconds.  [Nanoda 0.4.17](SOURCES.md#compiler-and-libraries) checked 120,754 declarations in 1 hour 25 minutes 34 seconds on nine cores, printed the same three axioms, and reported no errors.

The 1,598,576,386-byte export has SHA-256 digest `2d5398b0c3d5c037f53d6cd59f05828beac1e8bf7805d6164d1c77c63e3d9e25`.  I stopped the unfinished Nanoda runs on earlier revisions after locating all their targets in the combined export.  I moved the combined check from two cores to nine.  I compared the SHA-256 digests of the export and of the Nanoda executable across the two hosts.  Both matched.

These Bash commands use the [full build and separate verification](README.md#build).

```bash
set -e
lake env lean --run Replay.lean > .lake/replay.log
sed -n 's/^Replayed //p' .lake/replay.log > .lake/targets
mapfile -t results < .lake/targets
test "${#results[@]}" -eq 129
export LEAN_PATH="$PWD/.lake"
printf 'import KPZ\nimport ProveStatement\n' > .lake/BranchCheck.lean
lake env lean --root=.lake -o .lake/BranchCheck.olean .lake/BranchCheck.lean
lake env leanchecker --fresh -v BranchCheck
lake env leanexport BranchCheck -- "${results[@]}" \
  StatementCheck.clocks_exist StatementCheck.flat_deposition > .lake/branch.ndjson
sha256sum .lake/branch.ndjson
lake env leanchecker --from-export .lake/branch.ndjson

cat > .lake/check.json <<'EOF'
{
  "export_file_path": ".lake/branch.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true, "string_extension": true,
  "print_success_message": true, "print_axioms": true, "pp_to_stdout": true,
  "num_threads": 9
}
EOF
lake env nanoda_bin .lake/check.json
```

## Kernel replay

A fresh checkout of [the process theorem](https://github.com/jsmorph/ballistic-kpz-lean/commit/d6693bdb17a694223ad95b4369853ea74c4f57be) passed all 23,660 build jobs and all 1,224 explicit axiom reports.  I compared the 31 PaperLib and 194 TauCeti files with their recorded hashes.

The [replay program](Replay.lean) follows constants in types and values from each target theorem.  It rejects unsafe and partial dependencies and permits only `propext`, `Classical.choice`, and `Quot.sound`.  It calls the Lean kernel on that set in import order, starting with an empty environment at trust level zero.  It then checks that every dependency is present and each target is a theorem.

I stopped the first replay attempts as memory use grew and isolated two costly reductions.  In [joining paths](KPZ/Junction/Join.lean), comparing the meeting points by reflexivity caused the kernel to unfold both path selections.  Each point now equals the chosen vertex by a separate application of one projection lemma.  In the [toll estimate](KPZ/Sharp/Transit/Toll.lean), checking the constructor of `Clear` required reducing a large inequality.  The definition now uses the conjunction of the same two inequalities.

The 23,670-job build passed.  The [axiom audit](Audit.lean) checked 34,402 declarations in 2,389 KPZ modules.  All 1,244 explicit reports list the same three axioms.

`lake env lean --run Replay.lean` checked 107,483 declarations for 16 target theorems on one core.  The run took 6 minutes 40 seconds and used 8.6 GiB of peak resident memory.

After adding adaptedness, the build passed 23,672 jobs and the audit checked 34,415 project declarations in 2,390 modules.  All 1,248 reports used the same three axioms.  Replay checked 107,501 declarations for 18 targets in 6 minutes 24 seconds.

The full `lake env leanchecker --fresh -v KPZ` run on the [arbitrary-clock version](https://github.com/jsmorph/ballistic-kpz-lean/commit/d9e75640c8f8cf8f995889ce8e1edbfcfbb04b02) passed in 24 minutes 57 seconds on one core with 10.3 GiB of peak resident memory.  It included the imports outside the dependency set selected by `Replay.lean`.

The build with fixed units passed 23,674 jobs.  The audit checked 34,421 declarations in 2,391 KPZ modules and produced 1,250 axiom reports.

Replaying the fixed-unit version checked 107,507 declarations for 19 targets in 3 minutes 44 seconds.  On the arbitrary-clock version, the Lean kernel also accepted a 1,343,942,307-byte export of the 16 proof terms and their dependencies in 10 minutes 26 seconds.  Nanoda 0.4.17 checked the same 108,836 declarations in 4 hours 12 minutes with no type-checking errors.  I set `unpermitted_axiom_hard_error` to `true` and permitted `propext`, `Classical.choice`, and `Quot.sound`.  The first run reported `Unable to print axioms` because I omitted the printer destination.  Setting `pp_to_stdout` to `true` printed all three on a 16-declaration export.

The [version with the envelope estimates](https://github.com/jsmorph/ballistic-kpz-lean/commit/1bd877236f2acd0fdd62c8635266cd92a97201ca) passed 25,430 build jobs in a separate checkout.  The axiom reports matched byte for byte.  Replay checked 118,296 declarations for 114 selected results.  All 114 proof terms occur in the 1,576,871,298-byte export, with exactly the same three axioms.  Lean’s default kernel accepted the export in 5 minutes 51 seconds.

The build with the point-source profile passed 23,688 jobs.  The audit checked 34,493 declarations in 2,398 KPZ modules and produced 1,260 axiom reports.

The corrected point-source version passed 23,694 build jobs and 1,266 explicit axiom reports.  The audit checked 34,540 declarations in 2,401 KPZ modules.  The GitHub checkout reproduced the audit byte for byte.  The kernel replay checked 107,623 dependencies for 23 targets in 3 minutes 39 seconds.

The finite TASEP comparison passed 23,738 build jobs.  The audit checked 34,706 declarations in 2,413 KPZ modules and produced 1,275 axiom reports.

The Airy₂ version passed 24,626 build jobs.  The audit checked 34,858 declarations in 2,425 KPZ modules and 4,614 in 489 Armstrong library modules including the local import list.  All 1,295 reports used only the permitted axioms.

The GitHub checkout reproduced all 1,295 reports byte for byte.  The kernel replay checked 113,969 declarations for 30 targets in 4 minutes 6 seconds.  The finite-wedge build then passed 24,660 jobs with 35,060 project declarations and 1,304 reports.  A second checkout reproduced these reports, and the kernel replay checked 114,152 declarations for 32 targets in 3 minutes 56 seconds.  The deposition transfer build passed 24,680 jobs with 35,141 project declarations and 1,313 reports.

## Gaussian matrix edge

The [PaperLib proof](vendor/formal-papers/README.md) uses $N^{{2}/{3}}(λ_{\max}-2)$ for a normalized Hermitian matrix of size $N=m+1$.  The [upper triangular coordinates](KPZ/GOE/Sample.lean) of a full array of independent standard normals have the product Gaussian law.  Multiplying each diagonal entry by $\sqrt 2$ gives the matrix in the draft.  [Complexification and scaling](KPZ/GOE/Spectrum.lean) identify its spectral maximum with $\sqrt N$ times the largest eigenvalue in PaperLib.

The two real Airy functions solve $y''=xy$ with the same value at zero.  The recurrence for $Γ(4/3)$ identifies the two first derivatives there.  The [Wronskian identity](KPZ/GOE/Airy.lean) gives equality everywhere.  Each [Fredholm coefficient](KPZ/GOE/Fredholm.lean) then agrees after taking the real part of the complex series at $-1$.  The [matrix limit](KPZ/GOE/Limit.lean) therefore has the required tail, positive variance, and all moments.

The [audit](Audit.lean) checks the transitive axiom dependencies of declarations in all imported project and third-party modules against `propext`, `Classical.choice`, and `Quot.sound`.  Each unexpected dependency causes a Lean error.

## Sources

I compared the [source files](SOURCES.md#adapted-and-imported-lean-code) at `4585fdc` with the pinned upstream Git blobs, including the license files and attribution notices.  I checked the bibliography of all 31 PaperLib modules against the corresponding `annotations/PaperLib` records.  A source scan initially missed 14 modules in the full build because it skipped `import all`.  After I fixed the parser, its module lists matched Lean’s for `KPZ.Theorem`, `KPZ.ClockPath.General`, and `KPZ`.

The final column counts each module that contributed at least one declaration to the replay of Theorem 1.1.  The 153 modules under `vendor/` contributed 3,536 declarations.  The register lists adaptations in `KPZ/` separately.

The [Armstrong and Bou-Rabee argument for real times](https://github.com/nitromannitol/FPP-variance/blob/95ee324efc21343ba0149ef092418dffaf728ace/IsotropicVariance/Infra/TimeConstant/Fekete.lean) uses integer subadditivity, rounding, and a limit along multiples.  The flat mean is superadditive.  The proof here takes arbitrary real block lengths.

[Le Chen’s sharp tail estimate](https://github.com/chenle02/rmt-foundations-lean/blob/11ad927a9ff0bc7eee8648333dd8e81769603cd0/RMTFoundations/TracyWidom/TW1SharpRightTail.lean#L63-L81) uses the Airy Fredholm determinant definition of F₁ and gives the exponential coefficient 2/3 in §37.  The [order-one CDF identity](KPZ/GOE/Limit.lean) transfers the estimate to the matrix law.

[Armstrong’s landscape code](https://github.com/scottnarmstrong/KPZ-directed-landscape) targets GUE.  Theorem 1.1 uses the GOE edge law with diagonal variance two and off-diagonal variance one.
