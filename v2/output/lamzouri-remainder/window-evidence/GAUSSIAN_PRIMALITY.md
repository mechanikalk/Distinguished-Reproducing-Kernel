# Shortening the Gaussian-period primality test

[Lenstra and Pomerance, *Primality testing with Gaussian periods*](https://ems.press/journals/jems/articles/16019) gives a deterministic primality test using a finite algebra. [Algorithm 3.3 in the authors' final manuscript](https://math.dartmouth.edu/~carlp/aksfinal.pdf#page=10) selects the parameters, constructs the algebra and tests a sequence of shifted powers in Step 6. This project proves a shorter Step 6 **on the same algebra**. It also provides a standalone decision that constructs a specific two-frequency period when the conductor search succeeds.

## Verified comparison

Write \(L=\lfloor\log_2 n\rfloor+1\), let \(d\) be the degree, and let \(b\) be the reference count from Algorithm 3.3. Put

\[
 B=\lfloor\sqrt{2d}\rfloor,\qquad
 k=\left\lfloor\frac{LB}{4}\right\rfloor+2.
\]

The published Step 6 uses the positive shifts \(1,\ldots,b\), with \(b\) within one of \(\sqrt{d/3}\log_2 n\). Our replacement uses \(1,\ldots,k-1\). The zero shift is already certified by the pseudofield axiom \(\sigma(\alpha)=\alpha^n\).

For inputs of at least 32 bits that reach this step, given the stated pseudofield data, degree and rounding conditions, power exclusion and trial division through \(d\), Lean proves the following.

* Both scans accept exactly primes.
* On a prime, \(3(k-1)\le 2b\), and both scans complete.
* On a composite, both stop on exactly the same failure with exactly the same count.
* For any common nonnegative setup cost and any common positive cost for each shift, the reduced work is strictly smaller on primes. The work model allows different prices at different shifts. It counts shared setup plus attempted shifts. It omits any difference in the cost of computing the two cutoffs.

[PrimePeriodReplacement.lean](PrimePeriodReplacement.lean) contains the executable scans and **PeriodData.replacement**. [PrimePeriodAlgorithm.lean](PrimePeriodAlgorithm.lean) proves **PeriodData.work_comparison**. All names use namespace **CompactDualSpectrum**. The reference conditions in [PrimePeriodReference.lean](PrimePeriodReference.lean) use only the sides of the published inequalities needed for the proof.

This is a constant-factor improvement to the shift stage. The result does not lower the published \(\widetilde O((\log n)^6)\) bit-complexity exponent. The formalization takes the Step 5 pseudofield as input to the replacement. It does not reprove the paper's analytic existence theorem or its full multi-pair construction. Consequently the separate standalone decision has no proved total runtime advantage over the published search and construction.

## Why fewer shifts suffice

1. **Separate conjugates.** In a field image of the algebra, the \(d\) images of \(\sigma^i\alpha\) are distinct. A shorter period would contradict a unit condition for some prime divisor of \(d\). Their differences are units in the original ring. The Vandermonde matrix and the cardinality bound show that \(1,\alpha,\ldots,\alpha^{d-1}\) span. See [separation](PrimePeriodSeparation.lean) and [basis](PrimePeriodBasis.lean).
2. **Reduce at a prime factor.** Write \(n=pq\) with \(p\) prime. The degree-\(d\) polynomial relation for \(\alpha\) has exactly the \(d\) distinct orbit values as roots in the residue field. Thus the \(p\)-power operation translates the orbit by a fixed \(t\). On every tested shift the \(n\)-power translates by one. Injective Frobenius gives translation by \(1-t\) for the \(q\)-power. See [rotation](PrimePeriodRotation.lean) and [transport](PrimePeriodOrbit.lean).
3. **Reflect exponent pairs.** For \(0\le i,j\le B\), pair \(q^i p^j\) with \(q^{B-i}p^{B-j}\). Their product is \(n^B\). At least half have square at most \(n^B\), giving more than \(d\) such pairs. Two have the same translation. Unless \(n\) is a power of \(p\), they yield distinct \(u<v\) with \(v^2\le n^B\). See [PrimePeriodCollision.lean](PrimePeriodCollision.lean).
4. **Count products.** For each of the \(k\) factors choose a multiplicity in \(\{0,1,2,3\}\). Complementing digits by \(e\mapsto3-e\) gives at least half the products degree below \(d\), since \(3k<2d\). Interpolation at the orbit points and root multiplicities distinguish them. They all solve \(Y^v=Y^u\), forcing \(4^k\le2v\). [PrimePeriodBudget.lean](PrimePeriodBudget.lean) proves \(4n^B<(4^k)^2\), a contradiction. [PrimePeriodCriterion.lean](PrimePeriodCriterion.lean) then excludes all composites after the power screen.

## Compact dual and the standalone test

The compact chart has normalized response \(H(z)=(1+z/4)^{-3}\). On the unit circle it separates phases, and \(H(z^{-1})=\overline{H(z)}\). The sum \(\eta(z)=z+z^{-1}\) is the Gaussian period of the subgroup \(\{1,-1\}\). Its equality relation corresponds to equality of the compact responses up to conjugation. At prime conductor \(r=2d+1\), two exponents give the same period precisely when their squares agree modulo \(r\).

[PrimeGaussianKernel.lean](PrimeGaussianKernel.lean) certifies the period length using compact nonreturn for multiplier \(n^2\) and the return at \(d\). [PrimePeriodCompute.lean](PrimePeriodCompute.lean) pairs reciprocal coefficients in the cyclic product. The executable keeps the trivial character as well, giving \(d+1\) coordinates. It tests shifts zero through \(k-1\) because no Step 5 certificate was supplied. The saving for general pseudofields follows from the reflected collision and multiplicities. It does not assume inversion of an arbitrary Gaussian period is a conjugate.

[PrimeGaussianDecision.lean](PrimeGaussianDecision.lean) proves **gaussianPrime_iff** for all natural numbers and **gaussianPrimeInt_iff** for signed inputs. The search tries \(s\le d<2s\) with \(s=\lfloor(L-1)^2/3\rfloor+1\). A failed search invokes the previously verified [paired cyclic decision](PrimePaired.lean). The wrapper adds a base-two screen, early divisor tests and an exact trial shortcut when \(\lfloor\sqrt n\rfloor\le L^4\). No assumption on unproved prime distributions or RH enters the decision.

The order of \(n^2\) modulo an auxiliary conductor controls these Fourier modes. It cannot change the number of points of an elliptic curve or the order of its generator.

## Matched measurements

Median of three interleaved runs per procedure using the same irreducible degree-\(d\) quotient, one FLINT thread, Python 3.13.7 and python-flint 0.8.0. The table uses the rerun after the build completed. See the [raw observations](gaussian_period_timings.txt).

| Prime | Degree | Reference shifts | Reduced shifts | Reference median | Reduced median | Ratio |
|---:|---:|---:|---:|---:|---:|---:|
| 2,147,483,659 | 323 | 321 | 201 | 616.158 ms | 380.193 ms | 1.62× |
| 549,755,813,911 | 509 | 507 | 311 | 1,850.552 ms | 1,195.926 ms | 1.55× |

The [benchmark](benchmark_period_shifts.py) uses one eligible period pair per example, selected independently of the paper's multi-pair construction. It verifies the degree, irreducibility, exact order and zero-shift law before timing. The timings exclude selection, construction and validation. They measure the two Step 6 batches in FLINT. They are not timings of the Lean wrapper, which takes the trial shortcut on both example primes. The interpreted Lean implementation can be very slow on a large full batch.

## Reproduce

In the standalone package, with the pinned Lean and mathlib 4.29.1, run

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true --run PrimePeriodComputeTests.lean
lake env lean -DwarningAsError=true --run PrimeGaussianTests.lean
lake env lean -DwarningAsError=true --run PrimeGaussianBatchTests.lean
lake env lean --run PrimeGaussianRun.lean -7 0 1 2 67 341 2147483659
python3 -B benchmark_period_shifts.py
~~~

Python is only needed for the independent timing experiment. The archive includes the compiler log, regression results, benchmark measurements and source checksums. The workspace checker also supports **--aks-only --test-aks --gaussian-numbers 2 67 341**.
