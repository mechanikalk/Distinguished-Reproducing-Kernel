# Recursive harmonics and the P-256 sign test

We can certify the P-256 field prime, reuse two complementary traces and decide primality for all natural numbers. The decision uses a final exhaustive search. Lean proves that its number of seed tests can exceed any constant times the sixth power of the input length. **The general sub-sixth-power target remains open in this project.**

## Reproduce the results

Unpack the standalone archive and enter the `TracePrimality` directory. The project pins Lean and Mathlib to v4.29.1. It includes all local imports. The first build needs access to those dependencies.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true --run PrimeTraceTests.lean
lake env lean -DwarningAsError=true --run PrimeTraceRun.lean 5251 9131401 2158645721 2147509337 2149105433
lake env lean -DwarningAsError=true --run PrimeTraceRun.lean --exhaustive 7 77
```

The command-line program reports `unresolved` when the bounded tests have no answer. Use `--exhaustive` only for small inputs. It can trigger trial factorization and a scan of every residue. The proofs of specific large primes are compiled as theorems. The command-line program has no table of these answers.

## What the two signs determine

Write \(D_k(z+z^{-1})=z^k+z^{-k}\). The adjacent-trace ladder in [PrimeTraceLadder.lean](PrimeTraceLadder.lean) takes exactly \(2\lfloor\log_2 k\rfloor+1\) ring products for positive \(k\). Composition multiplies indices, including modulo a composite.

If the two Jacobi signs of \(a-2,a+2\) are negative, an odd prime must give \(D_{(n-1)/2}(a)=-2\). The [guard](PrimeTraceGuard.lean) tests this for both integer seeds. It rejects \(5251=59\cdot89\) and \(25651=113\cdot227\). Only the second seed rejects the latter.

The [response theorem](PrimeTraceEcho.lean) proves for every finite list of indices with product \(K\) that

\[
D_{(n-1)/2}(D_K(a)) = D_K(-2) = 2(-1)^K
\]

whenever the initial half-index answer is \(-2\). The P-256 prime and \(9{,}131{,}401=2{,}137\cdot4{,}273\) have all four negative signs and give these responses for **both** seeds. The theorem `traceObservations_insufficient` rules out every decision function of these four signs and the full two-seed table of normalized half-index responses. It allows queries at all depths. It says nothing against observing other frequencies, new seeds, divisors or the input itself.

[PrimeTraceProgression.lean](PrimeTraceProgression.lean) also proves the same four negative signs occur on arbitrarily large primes and squarefree semiprimes. The signs alone do not certify primality.

## What other frequencies add

[PrimeTraceP256.lean](PrimeTraceP256.lean) recursively proves the primality of the supplied field modulus \(p=2^{256}-2^{224}+2^{192}+2^{96}-1\), using \(b\) at the root and 41 intermediate prime proofs above 3. The [order calculations](PrimeTraceRelations.lean) give the following exact return periods.

| Seed | Order of a reciprocal lift | Half-index trace | Trace at \((p-1)/3\) |
|---|---:|---:|---:|
| \(b\) | \(p-1\) | −2 | −1 |
| \(G_x\) | \((p-1)/3\) | −2 | 2 |

Some index \(j\) with \(\gcd(j,p-1)=3\) takes \(b\) to \(G_x\). The reverse is impossible under any finite composition. These are multiplicative orders of reciprocal lifts. The elliptic-curve point order is a separate quantity. For other moduli the two integer seeds are simply reduced modulo the input.

For a factored index \(r\), the [joint check](PrimeTraceJointCheck.lean) requires both traces to return at \(r\). For every prime \(q\mid r\) and each prime divisor of the input, at least one trace must avoid returning at \(r/q\). A nested gcd tests this without factoring the input. The conditions \(4\mid r\), odd input and both half-index checks ensure that the two orders divide the same one of \(p_i-1,p_i+1\) for each prime divisor \(p_i\) of the input. Thus their least common multiple \(r\) divides that number. Taking \(r>\lfloor\sqrt n\rfloor+1\) rules out a small prime factor.

At \(n=2{,}158{,}645{,}721\) the projected orders divide 10,472 and 7,480. The joint certificate at 52,360 succeeds. [PrimeTraceCases.lean](PrimeTraceCases.lean) proves that no further chain on either projected seed alone can reach a sufficient order.

## Where automatic recursion stops

[PrimeTraceSmooth.lean](PrimeTraceSmooth.lean) extracts prime powers by trying divisors through the squared bit length. For \(e=n-1,n+1\) the widths are computed on \(e+1\). The [bounded attempt](PrimeTraceBranch.lean) projects both seeds by \(e/r\) onto the extracted part \(r\) and tries the individual and joint certificates. [PrimeTraceDescent.lean](PrimeTraceDescent.lean) can also certify the remaining cofactor of \(n-1\) recursively, using it alone or with the extracted part. Each level has at most one child.

The four 32-bit primes below have residue 41 modulo 144, four negative signs and no decision from the earlier cubic and Kummer attempt. These facts and the outcomes are kernel checked in [PrimeTraceCases.lean](PrimeTraceCases.lean) and [PrimeTraceBoundary.lean](PrimeTraceBoundary.lean).

| Input | Outcome |
|---:|---|
| 2,152,111,001 | Joint success at 247,000. The single checks miss 5 and 13 respectively. |
| 2,158,645,721 | Joint success at 52,360. Neither projected seed can suffice alone. |
| 2,147,509,337 | The factors in range give only 2,632 and 78. Recursion certifies 815,923. |
| 2,149,105,433 | The factors in range give 8 and 42. Both residuals are composite. |

For the last prime, the remaining factors are \(2017\cdot133187\) and \(6247\cdot8191\). With the first factorization supplied, **each** preferred seed passes the full predecessor check. This identifies missing factor information even with ideal seed orders. In particular, rejecting all unresolved inputs would reject a proven prime.

## Cost statements and their limits

Let \(L\) be the bit length of \(n+2\) for the automatic search and \(\ell=\lfloor\log_2 n\rfloor\) for the verification tree.

| Lean theorem | Proven quantity |
|---|---|
| [traceBranchOperations_le](PrimeTraceBranchWork.lean) | Both neighbouring attempts together use at most \(24L^2\) scheduled ring products and \(3L^2\) trial steps. |
| [traceAutoWork_le](PrimeTraceDescentWork.lean) | At most \(142L^5\) charged units on every input for the bounded descent. Its schedule weights products and trial steps by \(L^2\), allows a repeated split and adds an arithmetic allowance of \(64L^4\) per node. |
| [trace_fourth_power_certificate](PrimeTraceTight.lean) | Each prime has an accepting indexed certificate. Every accepted tree costs at most \(3\ell^4\) in the node model and \(9\ell^4\) for weighted ladder products. Finding factors, finding seeds and evaluating the index functions are excluded. |
| [traceRecursivePrime_iff](PrimeTraceRecursion.lean) | A complete decision by full predecessor factorization and recursive harmonic certificates, with no Gaussian or AKS decision call. |
| [traceHarmonicPrime_iff](PrimeTraceDecision.lean) | The complete decision with all preliminary tests agrees with `Nat.Prime` for every natural number. |
| [trace_guarded_above_six](PrimeTraceWorst.lean) | For any constant \(C\) and lower limit on the factors, some product of two distinct larger primes forces \(n+2>C\,\mathrm{bits}(n)^6\) top-level seed checks. |

The upper bounds are for specified mathematical counters. They do not include a machine-level bit-cost analysis of Lean, the separate sign and cubic/Kummer screens, or unbounded witness discovery. The final lower bound counts only the first exhaustive scan. In particular it already applies after the preliminary screens.

The proof chooses two large primes congruent to −1 modulo a common multiple of 60 and the four Jacobi periods. Each symbol at their product is nonnegative, so the negative-sign test is inactive. The [cubic orbit](PrimeTraceCubicAvoid.lean) avoids both critical polynomials at every step for each factor. The Kummer congruence fails and a sound order certificate cannot accept a composite. All residues are then tried. [PrimeTraceMiss.lean](PrimeTraceMiss.lean) gives a separate unbounded family of prime misses for the two neighbour tests and the older screens. Its predecessor obstruction requires the factor 2 in the list, so it does not rule out an isolated odd cofactor.

A uniform improvement over [Lenstra and Pomerance, *Primality testing with Gaussian periods*](https://ems.press/journals/jems/articles/16019) needs a different guarantee for deterministic discovery or rejection, together with an end-to-end bit-cost proof. The negative result concerns this algorithm.

## Checks

The standalone project contains 92 proof modules and 380 axiom reports. The audit accepts only `propext`, `Classical.choice` and `Quot.sound`. It treats warnings as errors and excludes proof placeholders, user axioms and native decision shortcuts. See `audit.txt`, `final_build.log` and `tests.log` in the archive.

The regression suite checks 8,400 adjacent trace pairs and product counts, both complete decisions on 0 through 256, and bounded results on every input from 2 through 4,096 against `Nat.Prime`. On the 562 primes from 5 through 4,096 the individual projections suffice for 214, the joint test raises this to 216, and recursive descent reaches 271. With base cases and older screens included, the combined test decides 277 of 564 primes and rejects 2,443 of 3,531 composites. These are coverage counts for this finite sample. They do not measure elapsed time or imply an asymptotic speedup.

