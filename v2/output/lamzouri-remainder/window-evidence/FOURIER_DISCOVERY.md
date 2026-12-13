# Third-index and higher harmonic witness discovery

The Lean development proves a uniform bound for finding fresh witnesses and a complete test when the prime factorization of the predecessor is certified. It also supplies an automatic procedure that takes only the integer, has a fifth-power work model and contains no exhaustive fallback. **The automatic procedure can return unresolved.** The prime 254699 is a kernel-verified example.

## Run it

The archive contains the local Lean sources, a Lake project, pinned Lean and Mathlib v4.29.1 dependencies, test programs, logs and checksums. The initial build needs the external toolchain and Mathlib dependencies. From the unpacked `FourierDiscovery` directory run

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true --run PrimeFourierTests.lean
lake env lean -DwarningAsError=true --run PrimeFourierRun.lean 233687 254699 636407 2149105433 202270894617907
```

The command-line answers are `prime`, `composite` and `unresolved`. Integers below 2 are labeled `neither`. The executable calls `traceFourier` in [PrimeTraceTree.lean](PrimeTraceTree.lean). The general AKS decision, trial factorization of the full predecessor, and exhaustive seed fallback are absent from that call path. In the test program, independent trial division supplies a reference answer and factor lists for the separate supplied-data interface.

## What recursion reveals

For \(a=z+z^{-1}\), write \(D_k(a)=z^k+z^{-k}\). Composing the harmonics in a list multiplies the indices. If their product is \(K\), the [third-index theorem](PrimeTraceThirdEcho.lean) shows that the P-256 coefficient has response 2 when \(3\mid K\) and −1 otherwise. The generator abscissa always gives 2 at this index. Both half-index responses are \(2(-1)^K\).

The [collision proof](PrimeTraceThirdCollision.lean) checks

\[
202270894617907 = 7111099\cdot28444393.
\]

This composite and the P-256 field prime have the same four negative Jacobi symbols and identical normalized half- and third-index responses for both seeds, for every finite chain. No function of these observations alone distinguishes the two. The statement concerns exactly those two return tables and signs. Other queries can add information.

For example, take the fresh split seed \(2+2^{-1}\). Its response at \((n-1)/3\) on the composite is \(y=202270866173513\). The [third-index filter](PrimeTraceThirdGuard.lean) proves that an odd prime in this class requires \(y=2\) or \(y=-1\). The kernel evaluates \(\gcd(n,y-2)=7111099\) and \(\gcd(n,y+1)=28444393\).

## A guaranteed search for fresh seeds

Let \(h=\lfloor\log_2 n\rfloor\) and \(L=h+1\). For every prime \(n\ge5\) and every positive \(r\le\lfloor\sqrt n\rfloor\), [traceFresh_guarantee](PrimeTraceFresh.lean) proves the executable search finds the least positive base \(a\) satisfying

\[
a<n,\qquad a\le4096h^2,\qquad a^r\not\equiv1\pmod n.
\]

The search needs no factor data. The period may depend on previous observations. This is a guarantee of escape from a proposed short period. It does not prescribe one primitive root or guarantee an escape for an arbitrary larger period.

The proof uses [subset counting](PrimeTraceSeedCount.lean), [numerical bounds](PrimeTraceSeedSize.lean) and [the witness theorem](PrimeTraceWitness.lean). A central binomial coefficient supplies many distinct small prime factors. Suitable equal-sized subsets give more than \(\sqrt n\) distinct products below \(n\). If every small base returned at \(r\), all products would be roots of \(X^r-1\) in the prime field. This exceeds its degree. The executable never constructs these subsets. [PrimeTraceShort.lean](PrimeTraceShort.lean) also bounds the search by \(4096(2\,\mathrm{bits}(r))^2\), which helps when a large factor leaves a short complementary index.

## Turning witnesses into a primality test

[traceDiscover_iff](PrimeTraceDiscovery.lean) takes a list of primes with multiplicities and product \(n-1\), in any order. Its Lean hypotheses require the list to be correct. No successful seed is an input.

1. Start with the common period \(r=1\). Query the split trace \(a+a^{-1}\) of each successive positive base at \(r\).
2. If it returns 2, continue. Otherwise [strip the supplied prime factors](PrimeTraceStrip.lean) from the exponent, obtaining a proposed order \(s\). The [prime-index gcd checks](PrimeTraceGrow.lean) certify that \(s\mid p-1\) for every prime divisor \(p\mid n\).
3. Replace \(r\) by \(\operatorname{lcm}(r,s)\). On a prime, a nonreturn forces at least a doubling. On any input a failed check or insufficient increase rejects. Reaching \(r>\lfloor\sqrt n\rfloor\) excludes every possible small prime divisor.

The key saving is that only a nonreturn triggers an order scan. [PrimeTraceDiscoveryWork.lean](PrimeTraceDiscoveryWork.lean) bounds the recorded probes by \(4096h^2\), factor scans by \(h\), and scheduled trace calls by \(4099L^2\). The weighted trace charge is at most \(8198L^5\).

[PrimeTraceFreshP256.lean](PrimeTraceFreshP256.lean) evaluates this algorithm on the P-256 field modulus. The kernel obtains acceptance after two probes and one order scan, then derives primality from this result and the prior proofs of the factors of \(p-1\). The proof uses no supplied P-256 witness. The automatic procedure on the same modulus remains unresolved.

## Automatic search and the exact remaining gap

At each node the algorithm tests the full and applicable third-index responses for the fresh base 2. It strips small prime powers through \(L^2\) from the predecessor. On the remaining cofactor it iterates the three seeds at successive indices \(2,3,\ldots,L\). The cumulative frequencies are factorials. [PrimeTraceSplitModes.lean](PrimeTraceSplitModes.lean) uses gcds to certify any split obtained this way.

A [large prime child](PrimeTraceLarge.lean) greater than \(\sqrt n\) suffices on its own. When the split gives two small children the procedure tries to certify both recursively. A composite child by itself establishes nothing about primality of the parent. An unresolved branch preserves that distinction.

| Input | Verified outcome |
|---:|---|
| 233687 | The residual 116843 splits as 331 × 353. The input is certified prime. |
| 636407 | The first residual is 318203. Recursion splits its predecessor's residual as 389 × 409 and certifies the original prime. |
| 2149105433 | The residual 268638179 splits as 2017 × 133187. The larger prime certifies the input. |
| 254699 | The residual 127349 equals 347 × 367. The scheduled modes miss it. The input is prime and the automatic result is unresolved. |

The [successes](PrimeTraceTreeExamples.lean) are direct kernel evaluations. [PrimeTraceCoverage.lean](PrimeTraceCoverage.lean) proves the exact arithmetic criterion `TraceReady` for a decision and the counterexample. Giving the same search the certified list \([2,347,367]\) settles 254699.

The automatic charge is bounded by \(800000L^5\) for **every input**, including unresolved ones. The proof uses the [one-child](PrimeTraceCascadeBudget.lean) and [two-child](PrimeTraceTreeBudget.lean) inequalities to account for the entire recursion. This schedule charges trial steps and trace products with quadratic bit-width weights. It allows for early exits. It excludes machine-level costs such as gcds, modular inversions, list handling, and runtime overhead. The supplied-list bound also excludes producing and validating the factor list.

Consequently neither theorem establishes a general bit-runtime improvement over [Lenstra and Pomerance, *Primality testing with Gaussian periods*](https://ems.press/journals/jems/articles/16019). Such a result still requires guaranteed arithmetic coverage and a complete bit-cost proof. The counterexamples concern this specific search and observation model.

## Verification

The standalone project has 65 proof modules and 285 axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` occur. Warnings are errors. The audit checks source correspondence, dependency order and the absence of placeholders, user axioms and native decision shortcuts.

The executable suite matched the least escaping base in 501 comparisons with direct powers. The automatic procedure correctly decided all 564 primes and 3531 composites in the interval 2 through 4096. The supplied-list method matched all 4092 reference decisions from 5 through 4096. The largest observed probe and factor-scan counts in that interval were 183 and 3. These are finite coverage results. See `tests.log`, `cli.log`, `audit.txt`, `final_build.log` and `SHA256SUMS` in the archive.

