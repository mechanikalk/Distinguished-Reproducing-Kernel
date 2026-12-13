# Arithmetic window and covariance extension

## December 11, 2026

The [higher harmonic witness search](FOURIER_DISCOVERY.md) proves a
quadratic bound on the interval of fresh seeds, combines their orders
and uses third and higher modes to split residual factors. The automatic
test has a fifth-power work model and reports unresolved inputs.
[Standalone Lean project and audit](FourierDiscovery.zip).

The [recursive harmonic proofs](TRACE_PRIMALITY.md) certify the P-256
field prime, combine the orders of two projected seeds and give a
complete primality decision. Lean also proves a lower bound on this
decision's final search and identifies the limits of the two sign tests.
[Standalone Lean sources, regression tests and audit](TracePrimality.zip).

The [cubic orbit and one-shift Kummer test](CUBIC_KUMMER.md) include the
horizontal-tangent calculation at \(a=-3\), the P-256 check and a deterministic
primality decision. The sub-sixth-power work estimate covers the early
attempt. Arbitrarily large primes require the fallback.
[Standalone Lean sources, tests and audit](KummerPrimality.zip).

The [Gaussian-period test](GAUSSIAN_PRIMALITY.md) shortens Step 6 of Lenstra–Pomerance
on the same pseudofield. It also supplies a standalone two-frequency decision
with a verified fallback. [Lean sources, tests and measurements](GaussianPeriodPrimality.zip).

The [paired Fourier primality test](PAIRED_PRIMALITY.md) is proved for all natural
numbers and has a signed wrapper. Lean verifies the reduced shift count at
the same modulus and the full-batch arithmetic comparison across the two
selected moduli. [Standalone Lean project and benchmarks](CompactDualReduced.zip).

## December 7, 2026

For the actual compact sum, Lean proves that
`F((n+1)²)−F(n²) → 0` along the full sequence. For any positive tolerance,
any length, and any starting threshold, there is a consecutive block of
integer indices beyond that threshold on which every `F(n²)` is within
that tolerance of `sqrt(2)−2`. In particular, the same bound `|F(n²)|<1`
holds throughout arbitrarily long blocks. A bound on every sufficiently
large index remains open.
[Consecutive square estimates](ManuscriptConsecutiveSquares.lean)

Write `P=P_W`, `D=∫W`, `E_n=(P(n²)−Dn²)/n` and
`H_n=(4P(n²)−P((2n)²))/(2n)` for positive integer `n`.
Two applications of the compact recursion remove the intermediate prime
count at `2n²`. The pair `F(n²)+F(2n²)/sqrt(2)` approximates `H_n` with
absolute error below `3/(8192n)`. The physical weights of the two remaining
prime sums have disjoint supports. Their combined unsigned mass divided by
`2n²` tends to the positive constant `4D`.
[Compact pair, error and unsigned mass](ManuscriptCompactSquarePair.lean)

The exact arithmetic recursion is `H_n=2E_n−E_(2n)`. For each positive
integer `n`, the ordinary density limit makes `2^(−m)E_(2^m n) → 0`, and
`E_n = lim_m Σ_(0≤j<m) H_(2^j n)/2^(j+1)`. Thus a uniform bound on
`|H_n|` propagates to `|E_n|` with the same constant. Square interpolation
then yields the requested boundedness of `F(n²)`. The converse holds as well.
The known logarithmic saving gives a growing envelope of order `n/log n`
for the compact pair and its arithmetic approximation. Applying that envelope
term by term produces a harmonic series even along the ladder starting at
`n=2`. The signed series itself converges. [Exact arithmetic iteration](ManuscriptSquareDyadicRecursion.lean) ·
[Square interpolation](ManuscriptSquareInterpolation.lean) ·
[Boundedness criteria](ManuscriptSquarePairCriterion.lean)

Lean also constructs a strictly increasing integer subsequence with `H_n → −1`.
Conversely, a Gaussian strip zero with real part `β>1/2` would force
`|F(n²)|/n^δ` to be unbounded on every integer tail for every `0<δ<2β−1`.
Even the weaker estimate `F(n²)=O_δ(n^δ)` for every positive `δ` would imply
the Riemann hypothesis. [Paired recurrence](ManuscriptSquarePairRecurrence.lean) ·
[Polynomial excursions at squares](ManuscriptSquareZeroExcursions.lean)

For any number `k` of dyadic steps, put `b=2^k`. Summing the steps leaves
the single normalized weight `W(u)−W(u/b)/b` on the ordinary split primes.
Its Mellin transform at `s` is `(1−b^(s−1))M_W(s)`, where `M_W` denotes the
Mellin transform of `W`. At `s=1` the multiplier is zero. At any fixed point
of the open critical strip all choices `b≥2` retain at least the fraction
`1−2^(Re(s)−1)>0` of the magnitude of the original coefficient, and the
normalized coefficient tends back to `M_W(s)` as the depth increases.
[Completed prime sum and Mellin transform](ManuscriptDyadicEndpointMellin.lean)

A separate sequence tests how much follows from the recurrence alone. Put
`e(r)=−1+sqrt(r) sin(π log(r)/log(2))` and `h(r)=2e(r)−e(2r)`.
It has `e(n)/n→0`, `h(2^k)=−1` for every `k`, and adjacent increments
tending to zero. For every fixed length, the whole integer block starting
at `2^k` converges uniformly to that bias. Yet `|h(3·4^k)|→∞`.
This example tests the proposed inference from good blocks to an entire
tail. The arithmetic estimate for the actual split primes remains open
in this development. [Dyadic recurrence counterexample](SquareDyadicCounterexample.lean)

## December 5, 2026

Let `F(x)` be the finite compact Fourier sum at the manuscript’s prescribed
cutoff and `S(x)=2P_W(x)−P_W(2x)`. The unconditional all-scale envelope is
`|F(x)| ≤ 355 sqrt(x)` for real `x≥4`, and `F(x)/sqrt(x) → 0`.
The absolute cutoff error `|S(x)−sqrt(x)F(x)|` is less than `1/4096`
for every positive real `x` and tends to zero. The centered count reconstructed
by the dyadic series has the same error bound in its original units.
[All-scale envelope](ManuscriptCompactCancellation.lean) ·
[Absolute cutoff bounds](ManuscriptCompactTailRate.lean)

The zero-frequency term divided by `sqrt(x)` tends to
`a=(2−sqrt(2))(4−sqrt(2))/4`. The sum of every other retained frequency
divided by `sqrt(x)` tends to `−a`. These are limits for the actual prime
weights including primes at either endpoint of the shell. If the two terms
are denoted by `Z(x)` and `R(x)`, then `R(x)/Z(x) → −1`.
A single bound for `|F(x)|` is equivalent to boundedness of
`sqrt(x)|R(x)/Z(x)+1|` on a tail. That rate remains unproved.
[Sharp shell limit](ManuscriptSharpShell.lean) ·
[Leading arithmetic terms](ManuscriptOrbitZeroAsymptotic.lean) ·
[Continuum cancellation](ManuscriptCompactMainTerm.lean) ·
[Equivalent rates](ManuscriptCompactUniformity.lean)

At every large real scale, replacing `x` by the next integer square makes
an error tending to zero in `F`. Consequently eventual boundedness on the
integer squares is equivalent to boundedness on the entire half-line `x≥4`.
There is also a single cofinal sequence `u_n` on which `F` converges to
`sqrt(2)−2` uniformly on `[u_n,u_n+L sqrt(u_n)]` for each fixed `L≥0`.
Any uniform bound for `|F|` must be at least `2−sqrt(2)`.
[Square sampling and recurrent intervals](ManuscriptCompactRecurrent.lean) ·
[Uniform boundedness criterion](ManuscriptCompactUniformity.lean)

For the fixed weight `V(u)=2W(u)−W(u/2)`, put
`T=∫_[1/2,4] |V′(u)| du`. Lean proves the identity
`S(x)=−2∫_[1/2,4] (θ(xu;4,1)−xu/2) V′(u) du` for every `x>0`.
A uniform bound on this weighted integral divided by `sqrt(x)` would
give the requested constant. Two numerical applications have a published
arithmetic premise. Lean bounds the variation of this specific packet by `T≤252.312`.
With Theorem 1.9 of Bennett, Martin, O’Bryant and Rechnitzer, this gives
`|F(x)|<2092` for every real `4≤x≤10^13`. Their Corollary 1.7 yields
`|F(x)| ≤ 48.444 sqrt(x)/log(x/2) + 1/(4096 sqrt(x))` for `x≥2·10^6`.
The two Lean application theorems state the authors’ respective theta
inequalities as hypotheses. [Partial summation](ManuscriptThetaDiscrepancy.lean) ·
[Transfer of theta estimates](ManuscriptCompactThetaBounds.lean) ·
[Variation of the log packet](ManuscriptAutocorrelationVariation.lean) ·
[Numerical bounds](ManuscriptDyadicVariation.lean) ·
[Bennett et al., Corollary 1.7 and Theorem 1.9](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf)

## December 3, 2026

Let `E(x)=P_W(x)−Dx` for the manuscript's ordinary split-prime count.
Lean constructs a strictly increasing sequence tending to infinity on which
`E(x)/sqrt(x) → −1`. Every proposed uniform constant for `|E(x)| ≤ C sqrt(x)`
must therefore satisfy `C≥1`. For every `C>1` there is a `c>0` and arbitrarily
large `u` such that the estimate with this same `C` holds for **all** real
`x` in `[u,u+c sqrt(u)]`. Coverage of the entire half-line is still open.
[Recurrent scales and intervals](ManuscriptRecurrentScales.lean)

The coefficient `−1` comes from the prime squares. The centered Gaussian
prime-power window has a Mellin continuation through the real segment
from `−2` to `−1/2` in the reflected variable. Landau's positivity argument
then gives arbitrarily late scales at which that centered sum is smaller
in absolute value than any prescribed positive multiple of `sqrt(x)`.
Removing the higher powers subtracts `sqrt(x)+o(sqrt(x))`. The dyadic
difference removes `(2−sqrt(2))sqrt(x)+o(sqrt(x))`.
[Mellin continuation](GaussianWindowContinuation.lean) ·
[Positivity argument](LandauSmallScales.lean) ·
[Prime-square coefficient](ManuscriptPrimeSquareBias.lean) ·
[Transfer to ordinary primes](GaussianPrimeSquareTransfer.lean)

Periodizing the log autocorrelation with period four gives the signed sum
`S_W(x)/sqrt(x)` exactly as a Fourier series of prime sums on the shell
`x/2 ≤ p ≤ 4x`. The support of the physical packet prevents overlap
with another period there. At `x≥4` it suffices to keep frequencies
`|n|≤2^(k+10)` with `k=max(2, ceil(sqrt(log(sqrt(x))/log(2))))`.
The normalized omission is bounded by
`(2+sqrt(2))·16 log(4)·π²/3 < 250` and tends to zero as `x→∞`.
Uniform boundedness in `x` of the signed
finite sum is equivalent to the requested estimate for `E(x)`.
The zero-frequency contribution to that normalized sum grows at least
as fast as a positive multiple of `sqrt(x)`. Cancellation among the
retained frequencies is the outstanding arithmetic estimate.
[Exact circle expansion](ManuscriptCompactOrbit.lean) ·
[Finite sum and error](ManuscriptCompactCutoff.lean)

If `F(x)` is this finite compact Fourier sum, the ordinary dyadic partial
sums of `(1/2) Σ 2^(−j/2) F(2^j x)` converge at every `x>0` to a response
`U(x)`. Lean proves the exact recursion
`U(x)=F(x)/2+U(2x)/sqrt(2)` and the asymptotic agreement
`U(x)−E(x)/sqrt(x) → 0`. The error is bounded by `250/(2−sqrt(2))`
at every positive scale. The requested uniform estimate holds exactly
when `U` is bounded on `[4,∞)`.
[Compact reconstruction and dyadic recursion](ManuscriptCompactReconstruction.lean)

On the angular circle with characters indexed by the primes, Haar
mean-square convergence and evaluation at the identity give different
limits for the same dyadic partial sums. The boundary term vanishes
in the Haar norm and tends to the positive density `D` at the identity.
For the signed prime polynomial the diagonal Haar energy is asymptotic
to `2 x log(x) ∫ (2W(t)−W(t/2))² dt`.
[Haar and identity limits](ManuscriptTorusRecursion.lean) ·
[Angular energy and prime-pair correlation](ManuscriptCompactModes.lean)

## December 1, 2026

The fixed window in *One Faithful Packet for Unbounded Arithmetic Closure*
uses `r=1/4`. Its log-coordinate density `g` is the infinite
convolution of the paired tilted boxes of half-widths `1/16, 1/32, …`.
The radial weight is `W(y)=y^(-1/2)∫ g(t)g(t−log y)dt` for positive
`y` and zero elsewhere. Lean constructs the infinite product measure,
identifies the Mellin transform of this weight with `M(s−1/2)^2` on
the closed strip, proves it is nonzero there, and proves that the
physical window is smooth with `0≤W≤32`.
[Manuscript definition](../../../../papers/riemann-hypothesis/tex/main-faithful-packet-cancellation.tex) ·
[Physical window and transform](ManuscriptSmoothWindow.lean) ·
[Smoothness](ManuscriptPacketSmoothness.lean)

Let `S_W(x)` be the completed frequency-one sum of
`2 log(p)[2W(p/x)−W(p/(2x))]` over primes `p≡1 mod 4`.
The continuous main term of this dyadic weight integrates to zero.
At every positive scale, `S_W(x)/sqrt(x)` equals a specified average of
errors in weighted split-prime counts on intervals. Their density main
terms cancel for each interval center and radius. At some real scale
`5<x<13/2` the positive contribution from 5 exactly balances those
from 13 and 17, and the sum vanishes.
[Arithmetic identity](ManuscriptPrimeIntervals.lean) ·
[Exact finite cancellation](ManuscriptLocalCancellation.lean)

For every `ε>0` there is an `X` such that `|S_W(x)| ≤ ε x` for
every real `x≥X`. The completed coprimality Fourier sum at frequency
one obeys the same estimate uniformly over all cutoffs `N>2x`.
The proof applies smooth Wiener–Ikehara to the
von Mangoldt coefficients in the class 1 modulo 4. The integral of
the dyadic weight is zero. Removing all higher prime powers from
twice the resulting sum costs at most `3584 sqrt(x)` for `x≥4`.
The proof gives a limit for the remaining prime sum with no
square-root rate. Its Mellin transform also has an explicit Abel
limit at 1 and vanishes in the Abel limit at each nonzero dyadic harmonic.
[Sublinear cancellation](ManuscriptSplitCancellation.lean) ·
[Abel limits](ManuscriptAbelCancellation.lean)

Write `P_W(x)=2∑ log(p) W(p/x)` over the split primes.
Its limiting density `D=lim P_W(x)/x` is positive and equals
`M(1/2)^2`. At each starting point `x>0` the partial sums of
`∑ S_W(2^j x)/(2^j x)` converge to `2(P_W(x)/x−D)`.
This dyadic identity gives a quantitative equivalence on `x≥4`.
A bound `|S_W(x)| ≤ C sqrt(x)` gives
`|P_W(x)−Dx| ≤ C sqrt(x)/(2−sqrt(2))`. In the reverse direction,
a discrepancy constant `C` gives a signed-sum constant `(2+sqrt(2))C`.
[Density and its exact constant](ManuscriptSplitDensity.lean) ·
[Dyadic limit and square-root rates](ManuscriptDyadicRate.lean)

The general smooth Wiener–Ikehara proof is adapted to Lean 4.29.1
from mathlib. The five compatibility and theorem files carry their
source notices.
[Local theorem](WISmooth.lean) ·
[Upstream mathlib source](https://github.com/leanprover-community/mathlib4/blob/4e3e35e1776720305136144319b8f5a7b9501796/Mathlib/NumberTheory/LSeries/WienerIkehara.lean) ·
[License](MATHLIB-LICENSE)

For this same weight, a uniform bound on `|S_W(x)|/sqrt(x)` for
all `x≥4` implies mathlib's `RiemannHypothesis`. A Gaussian strip
zero with real part greater than one half would force arbitrarily late
excursions above every such bound. The all-positive-scale estimate is
equivalent to a single discrete assertion. At square scales `x=n²`
with integer `n≥2`, it suffices to bound the signed sum by `C n`
uniformly, using just the first paired box and the next `⌈log₂ n⌉`
pairs. The uniform square-scale arithmetic estimate remains open here.
[Fixed-packet implication](ManuscriptFrequencyOne.lean) ·
[Finite approximation](ManuscriptPacketTruncation.lean) ·
[Square sampling theorem](ManuscriptSquareScales.lean)

## November 21, 2026

The denominator shift in §12.3 of the June 2026 *Gaussian-Rational
Arithmetic Nodes* manuscript gives an exact recursion at the ramified
prime. The [prime-power calculation](RamifiedPrimeRecursion.lean) bounds
its contribution at every positive scale. The [odd-norm decomposition](GaussianOddWindow.lean)
identifies the remaining part of the full Gaussian signed sum at every
dyadic iterate. The [coprimality Fourier calculation](SriramRamanujanModes.lean)
uses the formula on page 18 to express the signed sum at a finite cutoff
through the actual first modes of the coprimality indicator.
The [Euler recursion](GaussianEulerScale.lean) adds each rational prime
using the three scales `x`, `x/p`, and `x/p²`. At every positive `x` the
[finite Euler calculation](GaussianEulerSignedSum.lean) gives the exact
signed sum for the manuscript's real annular weight, with a norm-two
correction that vanishes for `x>2`. Its growth as `x` and the prime
cutoff increase is the remaining estimate.

At the completed cutoff the first modes cancel every odd norm with at least
two distinct prime divisors and its double. Pairing a split prime with its
double leaves the weight `2 log(p) [2W(p/x) − W(p/(2x))]`.
For a real weight supported in `(1/2,2]` with `0 ≤ W ≤ B`, the full
Gaussian signed sum differs from the sum of these first-prime weights by
at most `112B sqrt(x)` for every `x ≥ 4`. The corresponding uniform
square-root bounds are equivalent on all positive scales.
[Fourier coefficients](CompletedModeCancellation.lean) ·
[Prime-power error and global equivalence](CompletedPrimePowerError.lean)

Across a common period the mixed Fourier terms with unequal moduli sum
to zero. Every unit residue gives the original arithmetic value. For
distinct prime moduli the unweighted cross term is +1 at each such
residue. For continuous `W` with `W(1)>0` and `W(1/2)=0`, summing the
absolute values of the surviving paired prime weights exceeds every
uniform square-root bound. At scales equal to split primes, even the
full-period mean square of the *first-prime* modes can exceed every
constant times the scale. Controlling the signed sum at a unit residue
requires cancellation among its surviving prime weights.
[Period calculation](SplitModeOrthogonality.lean) ·
[Variation and second moment](SplitPrimeVariation.lean)

A Gaussian strip zero at which the packet's Mellin transform is nonzero
forces excursions at arbitrarily large physical scales, simultaneously at
every cutoff containing that scale's entire window. For a packet detecting
every right-of-line Riemann zero, a square-root estimate at even one
completed cutoff per sufficiently large scale implies mathlib's
`RiemannHypothesis`. [Completed-cutoff detection](CompletedCutoffDetection.lean)

For the triangular test window that rises linearly from zero at `1/2` to
one at `1` and falls to zero at `2`, the Mellin transform is explicitly
nonzero throughout `Re(s)>0`. Its signed first-split-prime bound by itself
implies `RiemannHypothesis`. This test window is distinct from the
manuscript's smooth packet. Within the wider class of continuous windows,
there exists one fixed `0 ≤ W ≤ 1` supported on `[3/4,5/4]` with
`W(1)>0` whose signed sum exceeds every square-root envelope in magnitude
at arbitrarily large scales. Every completed Euler cutoff at each such
scale exhibits the excursion. [Explicit tent](CompletedDetectingPacket.lean) ·
[Continuous-window counterexample](ContinuousWindowCounterexample.lean)

Iteration also gives an unconditional estimate for the actual signed
weights at adjacent physical scales. Write `S(x)` for their sum. For
any `m ≥ 1`, averaging `S(2^k x)/(2^k x)` over `0 ≤ k < m` gives
absolute value at most `8 B log(4)/m`. For continuous weights some
`y` in `[x,2^m x]` satisfies `|S(y)|/y ≤ 8 B log(4)/m`. The estimate
selects a scale in each block. The square-root estimate for the manuscript
would have to hold at each prescribed scale. [Dyadic telescope](SignedSplitScaleAverage.lean)

The [height iteration](FloorIteration.lean) and [first off-line ordinate
theorem](FloorLocalExtension.lean) distinguish a positive local increase
from an increase that exhausts all heights. The [four-point spectrum](FloorQuartet.lean)
passes the finite signed bound at any chosen stage and violates the
proposed next floor. The [arithmetic tail](FinitePrimeWindowTail.lean)
and [frequency-shifted probe](FloorFrequencyShift.lean) work with the
Gaussian prime-power sum itself. The derivations and their hypotheses
are in the final section of the [low-zero calculation](zero-height-floor.txt).
For a packet whose Mellin transform detects a given zero, the
[arithmetic detection theorem](FloorArithmeticDetection.lean) proves
that an off-line zero forces arbitrarily late excursions in magnitude
of the genuine prime-power sum. For the original split-prime sum,
the [transfer theorem](FloorSplitDetection.lean) proves such excursions
for every exponent strictly between one half and the zero's real part,
under its real-weight and support hypotheses. The finite-scale induction
requires an upper bound on the first scale at which a violation occurs.

The [low-zero calculation](zero-height-floor.txt) applies a common
verified height to both factors of the Gaussian zeta function. For
the fixed packet it yields the explicit paper bound
`|2P_K(x)−P_K(2x)| ≤ 10282 sqrt(x)` for `4 ≤ x ≤ 2^1424`.
Using the full common published height of 25,000,000 improves the
endpoint to `2^1580`. The [forward implication](FloorIteration.lean)
keeps the finite zero verification, the zero weights and the
explicit-formula remainder as hypotheses.
The proof lists the published finite-height inputs and gives the
corresponding one-sided estimate for ordinary split primes.
The [independent zero-free rectangle](GaussianZeroOrdinateFloor.lean)
uses compactness and real-axis nonvanishing. Its Riemann input
`RealZeroExclusion.lean` is a copy of the project's standalone proof
in `papers/riemann-hypothesis/root-packet-proof/lean`. The
[tilted-box proof](TiltedPacketHeight.lean) bounds the full infinite
product above the numerical cutoff.

The [compact-dual calculation](compact-prime-comparison.txt) realizes
the signed dyadic prime sum as the value of a homogeneous section at
`[1:1:0]`. Lean proves a square-root estimate at almost every fixed
circle phase along all sufficiently large dyadic scales. The arithmetic
phase is zero. A separate exact computation with the ramified prime
`1+i` removes the former small-divisor main term under Gaussian Möbius
inversion. Starting with the equation `riemannZeta ρ = 0`, Lean also
computes a nonzero residue for the inverted series at ρ. At the
arithmetic phase the packet and the classical zero-free region give
the bound `Cx exp(−c(log x)^(2/3))` on paper. A square-root bound
there remains open.

The [projective derivative](CompactPrimeJacobian.lean),
[lattice and Möbius identities](RamifiedGaussianWindow.lean),
[pole and residue at each zeta zero](RamificationMultiplier.lean),
[Dirichlet series of the signed coefficients](GaussianParityLSeries.lean),
[smoothed Gaussian prime transform](GaussianPrimeWindowMellin.lean),
[sum over the zero-free region](ResonanceDecay.lean),
[positivity of the Dirichlet beta function on the real axis](DirichletBetaPositive.lean),
[compact section](CompactPrimeTorus.lean), and
[almost-everywhere bound](CompactPrimeAlmostEvery.lean) are checked by
running `python3 -B output/lamzouri-remainder/window-evidence/check_compact_prime.py`
from `v2`. The same command checks the
[unitary covariance estimate](CompactFilteredCovariance.lean). The
Poisson decay bound for the original packet and the estimates near the
arithmetic phase are written out in the calculation.

The Gaussian arithmetic form is positive at support width **47/20**. For
the faithful packet supported in `[-1/4,1/4]`, the manuscript's local
orbit therefore agrees with its arithmetic covariance for every
`|t| < 37/20`. Each row below uses outward-rounded Arb arithmetic for
the low block and analytic estimates for all omitted modes.

| Width | Low modes | Last explicit column | Gamma terms | Precision | Certified lower bound on the form |
| --- | ---: | ---: | ---: | ---: | ---: |
| [9/4](width-9_4-certificate.json) | 512 | 16,384 | 48 | 384 bits | 0.00000001 |
| [47/20](width-47_20-certificate.json) | 640 | 32,768 | 50 | 448 bits | 0.000000001 |

Both widths include the norm-9 Gaussian edge. Retaining a second explicit
term in each cross column bounds the remaining scalar tail by a constant
times `1/(K^5 λ_{K+1})` for fixed width and low block. The output files
contain every pivot interval and the hashes of the verifying scripts.
The [tail derivation](schur-tail-expansion.txt) gives the constants and
the passage from the finite Schur test to the full quadratic form.
An independent run of the [original estimator](width-9_4-original-method.json)
at 9/4 retained 262,144 columns. All 512 interval pivots passed after
subtracting the same margin of 0.00000001.

For unbounded widths, [the even-packet argument](even-packet-bound.txt)
reduces the independent compact-dual route to a one-sided estimate
comparing two adjacent scales for the ordinary primes congruent to 1
modulo 4. The difference cancels the main term exactly. The note also
derives the loss from estimating each reflected overlap separately and
the part of a Gaussian lattice estimate that transfers through Möbius
inversion. The signed prime estimate remains open.
The analytic continuation argument for the packet is written at paper
level. Lean verifies the [dyadic recursion](DyadicSignedRecursion.lean),
the [higher-prime-power bound and Gaussian logarithmic derivative](GaussianPrimePowerTail.lean),
the [reflected overlaps](ReflectedPrimeWindow.lean) and the
[positive Laplace-moment identity](PositiveLaplaceMoments.lean).

To reproduce the new checks, run the following from the `v2` directory.
The verifier imports the two original matrix and interval factorization
modules from the adjacent paper's `scripts` directory.

```sh
w=output/lamzouri-remainder/window-evidence
export PYTHONPATH="$w/runtime"
python3 -B "$w/certify_window_tail.py" --width 9/4 --low-modes 512 --last-column 16384 --terms 48 --bits 384 --margin 1/100000000 --json "$w/width-9_4-certificate.json"
python3 -B "$w/certify_window_tail.py" --width 47/20 --low-modes 640 --last-column 32768 --terms 50 --bits 448 --margin 1/1000000000 --json "$w/width-47_20-certificate.json"
python3 -B ../papers/riemann-hypothesis/scripts/certify_width_transport.py --width 9/4 --low-modes 512 --last-column 262144 --terms 48 --bits 384 --margin 1/100000000 --json "$w/width-9_4-original-method.json"
python3 -B -m unittest discover -s "$w" -p test_window_tail.py
lake build Mathlib.NumberTheory.Chebyshev Mathlib.Analysis.Normed.Group.Tannery Mathlib.NumberTheory.LSeries.Linearity
lake env lean -DwarningAsError=true "$w/GaussianPrimePowerTail.lean"
lake env lean -DwarningAsError=true "$w/DyadicSignedRecursion.lean"
lake env lean -DwarningAsError=true "$w/ReflectedPrimeWindow.lean"
lake env lean -DwarningAsError=true "$w/PositiveLaplaceMoments.lean"
```

The following sections record the October 5 baseline.

## October 5, 2026

The existing interval certificate now succeeds at support width **X = 2.1**, extending the previously certified X = 2 window across the new prime-power edge of norm 8. The unchanged arithmetic form is strictly positive at this width, using the inherited analytic bounds for all omitted sine modes. This supplies another finite window for the local compact section construction. It does not identify its continuation with the arithmetic covariance for all times.

The complementary covariance experiment now reaches **t = 13.3**, with every Gaussian prime-ideal power of norm at most 984610 retained. Its sampled Gram matrices remain positive after doubling numerical resolution. These covariance calculations are floating-point evidence, separate from the interval certificate.

## Interval certificate at width 2.1

The original `certify_width_transport.py` was run without changes, using 384 low modes, cross columns through 65536, 40 Gamma terms and 256-bit Arb arithmetic. Its arithmetic packet is complete for 0 < X < log(13); at X = 2.1 the visible norms are 2, 4, 5 and 8. The coefficient for norm 8 is therefore included, rather than extrapolating the former packet.

The calculation verifies all 384 LDL pivots in the two parity blocks. It subtracts a finite Schur margin of 10^-7 and still proves positivity. The first high-mode weight is greater than 1.04982, and the bound on the omitted weighted cross-column remainder is less than 4.304 × 10^-7. The smallest certified pivot exceeds 0.00429936; this pivot is **not** an eigenvalue lower bound. Runtime was 188.6 seconds.

The output is [width-2_1-certificate.json](/Users/socrates/projects/physics/fpl/v2/output/lamzouri-remainder/window-evidence/width-2_1-certificate.json), with the complete pivot intervals in the file. The all-mode interpretation uses the analytic Schur and tail argument of the existing source. It is an interval computation, not a Lean theorem or a proof at unbounded widths.

## Wider window probes

The same weighted Schur calculation was explored in floating point before choosing certificate parameters. Increasing the number of explicit cross columns reduces a rigorously derived tail majorant, though the numerical evaluation below does not enclose roundoff.

| Width X | Low modes | Last cross column | Omitted remainder bound | Computed Schur minimum |
| --- | ---: | ---: | ---: | ---: |
| 2.1 | 384 | 32768 | 3.923 × 10^-6 | -2.351 × 10^-6 |
| 2.1 | 384 | 65536 | 4.304 × 10^-7 | 1.143 × 10^-6 |
| 2.25 | 512 | 131072 | 1.710 × 10^-7 | -4.555 × 10^-9 |
| 2.25 | 512 | 262144 | 1.912 × 10^-8 | 1.474 × 10^-7 |
| 2.5 | 768 | 262144 | 6.673 × 10^-8 | -6.597 × 10^-8 |

A negative entry means that this sufficient estimate failed, not that the arithmetic form has a negative direction. At X = 2.25, reducing to 384 low modes leaves the first high-mode lower bound near 0.064; that weak lower bound produces a Schur minimum near -4.38 even after refining the tail. Thus the choice of the low/high split matters independently of the number of cross columns. The 512-mode calculation is a promising next interval-certificate target and already includes norm 9. It has not been interval certified here.

The calculations are retained in `schur-probes.json`, `schur-refinement.json` and `schur-optimization.json` in this folder.

## Covariance beyond displacement 13

The unchanged faithful-packet formula was evaluated on 1331 points of [0, 13.3], at spacing 0.01. The complete arithmetic list has 38850 prime-ideal-power events through norm 984610. The first run used 131072 FFT samples, 32 product factors and 160 Gamma terms; the refined run used 262144 samples, 40 factors and 200 terms.

The largest change on the sampled covariance grid was 1.222 × 10^-7. In the refined run C(0) is approximately 8.3076050031, C(13.3) is approximately -2.2923285506, and the largest sampled absolute covariance for 13 ≤ t ≤ 13.3 is approximately 3.481596. A negative scalar covariance is compatible with a positive Gram matrix.

| Translates | Spacing | Maximum displacement | Refined smallest eigenvalue | Matrix change under refinement |
| ---: | ---: | ---: | ---: | ---: |
| 27 | 0.5 | 13.0 | 0.0354644 | 2.500 × 10^-7 |
| 54 | 0.25 | 13.25 | 8.461 × 10^-5 | 3.445 × 10^-7 |
| 41 | 0.3325 | 13.3 | 0.00129373 | 4.454 × 10^-7 |

The last column is the computed operator norm of the difference of the two matrices. The 54-vector matrix is ill-conditioned, with condition number about 5.71 × 10^5, but its resolution change is substantially smaller than its smallest eigenvalue. This is a convergence diagnostic, not an error enclosure or a positivity theorem between the sampled points.

Independent evaluations of the Gamma contribution by Fourier quadrature and its separated exponential series agree within roughly 3 × 10^-15 at t = 0.701, 0.8, 1 and 2. The omitted product-factor and Gamma-series bounds are recorded separately; they are analytic inequalities evaluated in floating point. They do not account for every FFT, interpolation or roundoff error.

The [reproduction script](/Users/socrates/projects/physics/fpl/v2/output/lamzouri-remainder/window-evidence/covariance_extension.py) writes [covariance-extension.json](/Users/socrates/projects/physics/fpl/v2/output/lamzouri-remainder/window-evidence/covariance-extension.json). The inherited million-norm guard limits this particular implementation to maximum displacement less than approximately 13.3155 when the radius is 1/4. No guard was weakened.

## What the new certificate can supply

At X = 2.1, the inherited strict-positivity construction can form the positive square root of the arithmetic form and transport its local derivative extensions into the infinite compact section tower. For the faithful packet of radius 1/4, the local covariance matching interval increases from |t| < 1.5 to |t| < 1.6. This consequence uses the existing construction; a new transported orbit was not numerically synthesized here.

These operators are the local derivative extensions A_X,theta. They are not identified with the monograph's denominator-node operator T_K or its resolvent. Accordingly, their truncations cannot serve as approximants R_n to the proposed native resolvent without a further operator identity. Nor do the local certificates choose the boundary phase or prove compatibility as X grows. The next concrete step on this route is to certify X = 2.25 and calculate compatibility of the local constructions on their shared arithmetic core, preserving the same pairing and action.

## Reproduction and provenance

The source files and prior certificate were preserved. [provenance.json](/Users/socrates/projects/physics/fpl/v2/output/lamzouri-remainder/window-evidence/provenance.json) records their SHA256 hashes, Python runtime, exact commands and scope. Python-flint 0.8.0 was installed only under this folder's `runtime` directory because neither available Python runtime contained it. Both NumPy and the source arithmetic routines were already available.

The 22 inherited tests in `test_width_transport` and `test_faithful_packet` passed. Their log is [source-regressions.log](/Users/socrates/projects/physics/fpl/v2/output/lamzouri-remainder/window-evidence/source-regressions.log). No full project build was run, and no arithmetic zero table, fitted spectrum or eigenvalue clipping was used.
