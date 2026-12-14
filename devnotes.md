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
- [ ] Compare the intrinsic scales.
- [ ] Prove the GOE identification, the scale ratios, and the response estimates.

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

The first rare length lies below `s³` by time compression and above every fixed multiple of `s` for large scales.  At a record scale, each finer mesh interval has enough disjoint crossing trials to give a summable bound on the probability of missing any connection.  The extension argument uses at most 16 connections per level.  Summing their costs bounds the change in defect when moving both ends of a path to the coarser mesh.  The grid estimates in [§5](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L625-L966) suffice for Theorem 5.1.  The draft states the two strip lemmas for real times.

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

In `Panels.cover_event`, the signs of the displacements in intervals of length T select a curve of slopes ±M.  The remaining vertical variation is bounded by the starting distance plus MN minus the sum of absolute displacements plus eight times the total excess on shorter intervals.  This gives the curve cover used in §13.

The [conditional success estimate](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L2569-L2640) uses k squares with m independent centers each and single-center hit probability p.  The event H of at least one hit per square has probability `(1−(1−p)^m)^k ≥ (mp/(1+mp))^k`.  The exterior event B on which success has conditional probability less than q is independent of H.  Therefore `P(B)(P(H)−q) ≤ P(H ∩ failure)`.  Each choice of centers costs at most `(k+1)δ p^k` in failure probability if the connecting legs fail with probability at most δ and each attachment fails with probability at most δp.  An attachment may depend on its own hit.  Summing over all m^k choices and taking q ≤ P(H)/2 gives `P(B) ≤ 2(k+1)δ(1+mp)^k`.  The tail bound in §9 bounds mp.  In `Activation.saving_trial`, the lower bound `p ≥ r^(−2−1/(8(k+1)))` allows q = r^(−1/4) for all large r.  The argument uses the original probability law throughout.

The proof of `Trials.conditional_success` places square i at fraction `1/3 + (i+1)/(3(k+1))` along the segment, with i starting at zero.  The grid step exceeds twice the support radius.  A margin in the speed bound absorbs rounding and a fixed guard interval on each side of each saving.  The local cost bound with tail of order 32 controls the two attachments.  Between guards, Lemma 10.1 supplies a path at bounded linear cost.  The dependence interval of each connection stops before the support of the next saving even when their spatial boxes overlap.  Each hit then gains at least r/2.  Choosing k large enough gives the prescribed negative price.  The proof holds uniformly over the comparable durations and interior velocities in the statement.

The [last step of Lemma 12.1](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L2725-L2756) admits a direct covariance proof.  Write Pᵢ for averaging over the middle of trial i, Fᵢ for its success indicator, and G for the indicator of a large defect of the alternative.  Let Eᵢ be the exterior event on which PᵢFᵢ ≥ q and Pᵢ(FᵢG) = PᵢFᵢ.  A trial for which any successful replacement forces G satisfies the second equality, even if the original choice depended on the whole path.

For increasing Fᵢ and G, Harris’s inequality makes Pᵢ(FᵢG) − PᵢFᵢ PᵢG nonnegative.  On Eᵢ the difference is at least q(1−PᵢG).  Integrating gives q E[1_{Eᵢ}(1−G)] ≤ Cov(Fᵢ−PᵢFᵢ,G).  Disjoint enlarged supports imply variance at most m for the sum of m centered terms.  Thus `Activation.family_bound` gives q E[∑ 1_{Eᵢ}(1−G)] ≤ √(m P(G)).  With m of order (L/T)² and P(G) of order 1/T, the fraction of opportunities relative to L/T vanishes when q√T tends to infinity.  The geometric replacement and the defect estimate remain open.

## Large savings on the trace

For [§13](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L2761-L2788), δ is positive and r is the largest integer between A and H for which `P(Y ≥ r) ≥ r^(−2−2δ)`, or zero for an empty set.  For weights between A and H that exceed 2r, the square root of the upper tail at u is at most `(max(A,u)/2)^(−1−δ)`.  Integration gives `2^(1+δ) (1+1/δ) A^(−δ)`.  This argument avoids dyadic levels.  The sparse-list bound controls these weights and the one-site tail controls weights above H in a deterministic tube.

The remaining weights belong to [A,2r].  For at most `1+N/(Kr)` signs, the expected maximum divided by N has leading terms of order `1/K` and `1/F` under the curve bound.  The fixed-mesh term tends to zero.  In `Trace.savings_small` the order of choices is the tube cutoff factor, F and K, the cover tolerances including δ, the threshold A, the mesh, then the path duration N.  In `Trace.NoSlow.small_tail`, confinement and the tour bound give `InTube`.  If some attainable speed exceeds the bound D on total movement per unit time by two, the slow-interval estimate at speed D+2 forces each sufficiently high retained level to be absent.  Otherwise the supremum of absolute attainable speeds, including zero, is finite.  Approaching it from below bounds the sum of absolute displacements.  The final incomplete interval costs at most one interval of length Kr in this comparison.  Together with the excess estimate this gives `Covered`.  The later path still needs the confinement, tour, excess, and slow-interval bounds.

## One-point concentration

In a finite box B with N rings, prepending one ring at the starting site increases the optimum by at least one.  Prepending any other ring cannot decrease the optimum.  For the history law, multiplying a word’s mass by its length gives t times the mass of the word without its first letter.  Consequently `t P(M=k) ≤ Cov(N, 1{M>k}) ≤ √(t |B|)/2` for the best score M in B.  This calculation needs one insertion position and no choice of insertion time.

If a maximizing path cannot be realized in the box, it visits a boundary site.  For a total score of at least `n = ⌈vt−h⌉`, split there at score k, capped at n.  Before time `(k+2h)/v`, that prefix reaches the boundary early.  After that time, the suffix exceeds its predicted score by at least h.  The first comparison uses `T d(x/T) ≤ vs−k` whenever `f(x,k) ≤ s ≤ T`, proved by adding a vertical segment to reach T.  This avoids a time grid and a separate edge estimate.  A union bound over the two sites and n+1 scores yields failure probability `O(1/t)` when `2t d(R/(2t)) ≥ (v+3)h` and `h = C√(t log(2t))`.

Power separation with exponent B gives this inequality at radius `⌈2t^(1−κ)⌉` for every `0 < κ < 1/(2B)`.  The finite-box probability bound gives the interval estimate by counting the possible integer heights.  At large times an interval about the mean of radius `t^(κ/2)/(8C)` has probability at most 1/2.  At bounded times the absence of a ring at the origin gives variance at least exp(−t).  This proves [Theorem 16.1](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L3616-L3626) under its stated shape hypothesis.

## Signed barriers

The §17 argument can use independence of fresh clocks.  The observations in the departure neighborhoods of reachable sites determine the revealed region on every coherent completion.  Given the local repair estimate, failure at the next threshold forces failure for every completion agreeing on the remaining clocks.  Independence and iteration in `Barrier.barrier` bound the failure probability by `p^k + e/(1−p) + e`, where p bounds failure at one step and e bounds exceptions to repair and return.  The proof of `Barrier.bound_of_shape` derives repair and return from five uniform bounds on passage scores and displacements.  Assuming positive loss at speed 1/4 and the size constraints in `Barrier.Parameters`, the probability of a failure in a vertical strip is at most `C (n+1)² #strip exp(−m^(1/8))`.  This includes the bound on unit-step range.

The resulting bounds in `Barrier.signed_barrier` and `Barrier.signed_barrier_strip` apply to integer time cuts for every fixed finite moment.  The tail estimate includes an error of arbitrarily high inverse polynomial order.  For a point pair, `Barrier.mean_of_success` bounds the mean score deficit by a multiple of the threshold when the success probability stays above a fixed positive constant and the threshold grows at least as a positive power of time.  The full exponential tail for every threshold in the signed barrier lemma remains open.

## Pressure

The stopping searches in `PressureBlocks.attach` apply to countable sets of sites and integer times.  If each prescribed starting and finishing connection has probability at least 1/2, their addition reduces the probability of a passage by at most a factor of four, with the thresholds added.

For two nonnegative weights increasing under insertion of rings, `PressureBlocks.cut_product` bounds the expected supremum of the product on a prefix and its suffix by the product of the two expectations on the full history.  Refining a Poisson interval into independent pieces allows a cut inside a unit interval.

Assuming the local exponential moment bound and an upper crossing bound, summation over endpoint cells gives an upper estimate for tilted speed.  Duality then forces a positive exponential weight between a fixed pair of cells.  With a positive tilt the same argument forces a horizontal crossing when the width is small compared with the speed times the duration.  In the first-failure argument, the two stopping searches and a finite cover bound the upper tail of savings for arbitrary integer cuts with one end confined to a width interval.  Under the first-failure hypotheses, `PressureBlocks.Failure.fixed_cells` gives a positive probability of a passage between deterministic cells at any fixed positive fraction of the threshold for every positive integer duration up to half the failure time.

The [definition in §17](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L3741-L3769) uses the centered seed score.  The proof of `super_rate` applies to the mean and the logarithm of the uncentered exponential moment.  Both are nonnegative and superadditive.  Subtracting the speed term after dividing by time gives the pressure.  Jensen’s inequality and the single-site Poisson law give its two lower bounds.

Convexity follows by dividing each exponential by its expectation before applying convexity of the exponential.  The pressure vanishes at zero, so its secant slopes from zero are nondecreasing.  This gives uniqueness at every positive level and bounds the growth of the inverse scale `beta`.

For any positive `ε`, summing the free score probabilities with tilt `v(z+ε)` bounds the partition function at `z` by a geometric sum times `exp(t(exp(v(z+ε)) − 1))`.  Taking the limit in time and then in `ε` gives `ψ(z) ≤ exp(vz) − 1 − vz`.  In particular `ψ(z) ≤ (vz)²` for `0 ≤ vz ≤ 1`, so `β(s) ≤ v√s` for `s ≥ 1`.

For `d(x) = v − g(x)`, the width at level `u` is the last point of `[0,1]` with `d(x) ≤ u`.  Convexity gives monotonicity of `W(t) = t width(β(t)/t)` and of `β(t)/W(t)`.  Regular variation of `d` with index two is equivalent to the parabolic limit at the angular width.  Together with regular variation of β at index one third, this would give index two thirds for W.

For the dyadic envelope a in §17, a strict increase in `log aᵢ − α i log 2` implies that aᵢ equals β at that scale.  An angular drop near each such contact bounds the increase before the next scale with a prescribed drop.  Initial power growth and growth on bands starting at those scales give bounded gaps between contacts.  Monotonicity then gives lower power growth of β and contraction of the angular width.  The anti-concentration estimate in §16 gives the initial exponent assuming a bound on the mean deficit by the envelope.  The band estimate follows from the upper and lower road bounds and the price comparisons.  The proof uses the price count on an interval of scales and allows an arbitrarily large ratio between consecutive price scales.  The mean bound, angular drop, road bounds, and Propositions 8.3–8.4 remain open.

Inside any fixed cone of speed less than one, inaccessible pairs cost an exponentially small error in the mean.  The upper score bound gives a lower bound on the mean cost in terms of the shape deficit.  The planar exchange inequality for pairs gives discrete convexity after adding an exponentially small multiple of the squared displacement.

The local passage bound follows from two estimates.  `WindowTail` controls all pairs in a square of side twice the rounded spatial width.  `PointTail` controls one pair at speed at most 1/2 and shape cost below t^(3/4).  The window estimate implies a doubling inequality for the shape deficit.  The planar comparison then bounds every pair between two cells using four pairs of corners and the costs within each cell.  A weighted sum over cells and interior concentration cover the rest of the cone.

With lower power growth of β and a fixed factor K for which `4 w(t) ≤ w(t/K)` at all large t, nested grids at both ends of the interval give the upper half of `WindowTail` from `PointTail`.  The cell pressure bound supplies the lower half.  These scale and pointwise estimates remain open.

The bridge comparison uses independent bridges of a fixed duration s at each split, taking T to `2(T−s)` and doubling the displacement.  The centered tail for a fixed pair at speed at most 1/2, angular contraction, and lower power growth of β imply a mean bound near the center by induction from s to t at a fixed large ratio t/s.  This gives the window estimate.  Reusing the bridge comparison at small s/t bounds the absolute error of the mean by any fixed positive multiple of the shape cost plus a corresponding multiple of β when the shape cost is below `t^(3/4)`.  This replaces a separate iteration with rounded endpoints.  The two scale bounds and the centered tail remain open.  The relative estimate extends to all slopes below any fixed speed less than one.  For §20, convex secants give the change in the shape cost at a cut under the superlinear growth assumption on the loss.

A large displacement of a stationary optimizer forces a large displacement on a longer interval or an atypical passage cost in one of the two pieces.  Summation over annuli and iteration up to a final rough bound give `P(max |y−x| > C W(t) u^p) ≤ C exp(−u)` for every terminal site x and t,u at least one, with the maximum over all starting sites y attaining the optimum.  This uses the two scale bounds, the centered tail, and superlinear loss.

The optimizer tail and the passage bounds imply a stretched exponential tail for the spatial oscillation on windows of length `D u^q W(t)`.  The optimizing path identity and the exponential moment of the seed maximum give the temporal bound.  This proves the moment estimate at the intrinsic scale for every real p with `1 ≤ p < ∞` under the same scale hypotheses.

In Proposition 37.1, the transition weight from a cell of possible starting sites to an endpoint cell bounds the exponential of the centered score of any path between them.  Splitting a maximizing path at one time cut and integrating over independent intervals bounds the expected weight on the whole interval.  Iteration gives `s ψ(q) ≤ log B` if the expected weights at time `s` sum to at most `B` over endpoint cells.

The upper inequality follows from lower power growth of β, a positive probability of reaching all sites of a cell near the predicted height, and an exponential bound on the range of paths with small deficit.  Prepending an independent interval bounds nearby cells.  The range estimate makes the contribution from distant cells summable.  The resulting factor grows at most linearly in duration, so the logarithmic error is at most `C log(2T)`.

The same logarithmic error follows if the weights decay as `exp(−a|j|ʳ)` outside a polynomial number of cells, for any fixed positive `r`.  At cell size `⌈W(n)⌉`, the near-direction and far-direction bounds in §20 imply the crossing hypothesis.  Those bounds remain open.

## Poisson insertion

For the [clock calculation in §26](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L8995-L9110), a marked ring separates a history into two parts.  The sum over all such marks gives a measure of mass t on pairs of histories.  The finite-word probabilities and integration in the splitting time identify this measure with the integral of the two independent clock laws.  A pathwise sum of changes at successive rings telescopes.  A uniform linear bound on path depth with a random intercept of all finite moments justifies summation over the lattice in `Response.Marks.Controlled.generator`.  For a priced list on the left and a singleton on the right, planarity orders the rightmost optimal sites.  Coincidence first occurs when a ring merges optimizers at adjacent sites.  The integral of the two possible merger indicators over time, ring location, and the independent histories equals the final coincidence probability in `Response.Experiment.merger_sum`.  For the second observable, integrating over the price gives half the change in the second moment of the difference of heights when the list moves one site to the left.  The identity `Response.Experiment.response_sum` represents this quantity as the integral of a nonnegative local term X.  The bound X ≤ 16P² uses P equal to two plus the largest absolute difference of the future flat heights from the height at the marked site within distance two.  Comparing the integrals for the two observables remains open.

For §30, the probability of reaching a kth opportunity with no previous success obeys a geometric bound.  The proof charges failures at opportunity k to first successes there by a bounded change of measure.  Sampling one radius in each block gives an additional error at most exp(−k/4) times the mass when there are at least 3k blocks.  The signed integral bound in `Response.Trials.Tests.bound` uses invariance at previous tests and cancellation at success.  Its application requires those changes of measure for the paired clock histories.

## Comparison on expanding windows

For §32, cut a free path at geometric times chosen so the last time equals the prescribed horizon.  A bound on the endpoint at the last cut and iteration of the displacement estimate give a fourth-moment bound on flat oscillations under the scale and centered-tail hypotheses.  Combining this bound with gradient coupling gives `Response.IntrinsicCoding.transfer`.  For sufficiently small δ and a suitable positive b, the L² error on a window of radius `n^b W(n)` is at most `C β(n) n^(−2δ)` when `n^(1+ζ) ≤ N ≤ n²`.  This also uses diffusive moments and width bounds.

For a flat field H and a priced maximum U, write `F(s) = E (U − H(s))²`.  On replacing U by a singleton H(j), the difference of first differences of F equals −2 times the expected product of the price gap and the height increment.  Summation, transfer to equilibrium, and control of the omitted short interval give the mixed correlations.  The reduction `Calibration.StandardLaw.flat_law_of_step` requires the first-difference estimate on expanding windows.

The exchange comparison uses singleton references with right endpoints at distances m through 2m−1.  The responses sum to half the difference between two second moments.  Flat oscillation bounds this difference.  Averaging the exchange inequalities thus avoids a separate bound on the total mass in §32.  The proof `Calibration.StandardLaw.flat_law_of_exchange` assumes the scalar exchange inequality and a common rightmost endpoint with high probability.

A cut before one third of the horizon and the prefix displacement bound reduce the common rightmost endpoint estimate to the singleton meeting estimate of [§23](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L8292-L8307).  The proof uses planarity to pass from the two extremes of the initial window to the intervening sites.  In `Calibration.StandardLaw.flat_law_of_meeting`, the two open inputs to the comparison are `SingletonMeeting` and `ScalarExchange`.

## GOE exponential moments

For a probability measure with `log P(X > x) ∼ −(2/3) x√x`, the event `X > q²` gives a lower bound for `log E exp(qX)` with leading term `q³/3`.  For `0 < a < 1`, the upper tail makes `exp((2a/3)(X−1)₊^{3/2})` integrable.  Young’s inequality gives a matching upper bound as `a` increases to one.  This proves the implication used in [§37](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L13175-L13294).  The GOE tail estimate remains open in Lean.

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

The maximal walk inequality follows by summing bounds for increments over dyadic intervals.  The Gaussian walk has the required one-site bounds.  For stationary slopes, `Calibration.StandardLaw.flat_law_of_diffusive` requires the Lᵖ norm of each height at x to be at most `Cₚ√|x|` for every positive integer p.  The width ratio from joint convergence and a moment bound at distances up to one spatial width imply this diffusive estimate.  Together with the local passage estimate and the excursion tails, the diffusive bounds give localization for both laws.

Under the joint limits, the ratio of the spatial width to β has lower power growth.  With angular contraction this implies the superlinear bound for the loss.  The proof `Calibration.StandardLaw.flat_law_of_growth` now uses angular contraction, lower power growth of β, and the centered pointwise tail in place of the local passage and stationary moment assumptions.

## Fixed coefficient

The [final step in §39](https://github.com/jameshstephens/ballistic-kpz/blob/664382426b3d587ce6ba779cafcf1d474cdbab50/kpz.tex#L13831-L13859) uses the response asymptotic, the doubling bound, and regular variation.  The Lean proof compares the logarithms of the response divided by time on each sequence `m * 2^k`.  The doubling bound makes the errors summable with a geometric bound uniform in the starting integer.  Regular variation makes all the limits equal.  The bound at the starting integer gives convergence through the integers.  Monotonicity of the scale extends convergence to all real times by rounding.

The theorem `fixed_coefficient` assumes these three estimates and convergence in law and moments at the intrinsic scale.  It proves the limit of the response divided by time and the formula for the constant.  The implication `flat_law_of_intrinsic` also assumes the existence of a nondegenerate GOE edge law.  Both statements quantify over a scale and response.  The inputs for the deposition model remain open.

The implication `Calibration.SubsequenceLimits.flat_law` specializes the scale to β.  The centered exponential bound gives uniform bounds for even moments of the normalized height.  Weak convergence then gives convergence of every fixed moment, and the GOE right tail precludes zero variance.  The proof still assumes existence of the GOE limit and its right tail, lower power growth and a centered exponential bound, the subsequential laws, the finite-time upper pressure estimate, and the two response estimates.

The shorter reduction `Calibration.StandardLaw.flat_law` uses the GOE law with moments at the standard deviation scale and convergence of standard deviation ratios.  The pressure bound and a positive GOE right tail bound the ratio of the standard deviation to β.  The logarithmic pressure error rules out a subsequential ratio of zero.  Calibration determines the remaining possible limits.  This proof replaces the centered exponential bound and the subsequential-law assumption by the two standard-deviation hypotheses.

In `Calibration.StandardLaw.flat_law_of_local`, the remaining passage estimate concerns starts in a single cell and absolute velocities up to 0.99.  Translation and a union bound add the spatial logarithm from §20.  Beyond that range, the exponential estimate of §4 gives a linear deficit.  These estimates bound the contribution of distant cells.  At times when β increases by a factor of at least two over a factor of 64 in time, the pressure bound forces the standard deviation to exceed a positive multiple of β.  At the other times the ratio of the standard deviation to β increases by the assumed scale ratios.  Together these facts give lower power growth and the logarithmic pressure estimate.

## Sources

The [Armstrong and Bou-Rabee argument for real times](https://github.com/nitromannitol/FPP-variance/blob/95ee324efc21343ba0149ef092418dffaf728ace/IsotropicVariance/Infra/TimeConstant/Fekete.lean) uses integer subadditivity, rounding, and a limit along multiples.  The flat mean is superadditive.  The proof here takes arbitrary real block lengths.

[Armstrong’s landscape code](https://github.com/scottnarmstrong/KPZ-directed-landscape) targets GUE.  Theorem 1.1 uses the GOE edge law with diagonal variance two and off-diagonal variance one.
