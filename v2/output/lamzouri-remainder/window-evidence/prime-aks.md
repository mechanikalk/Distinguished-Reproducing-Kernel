# Deterministic primality from compact kernel return times and cyclic shifts

The Lean entry points are `CompactDualSpectrum.fastPrime` and `fastPrimeInt` in [PrimeAKS.lean](PrimeAKS.lean). The main certificate of correctness is

```lean
theorem fastPrime_iff (n : ℕ) : fastPrime n = true ↔ n.Prime
```

The signed wrapper accepts exactly positive primes. Both algorithms use integer arithmetic.
The proof uses mathlib and does not assume RH. It adapts the [Agrawal–Kayal–Saxena argument](https://annals.math.princeton.edu/2004/160-2/p12) with a larger order threshold, a simple subset count, and a full batch of shifted identities. There is no claim of an asymptotic improvement over AKS.

## 1. How the compact dual detects order

In the project's [first affine chart](CompactPrimeJacobian.lean) take \(u=(z/2,0)\), \(v=(1/2,0)\), \(|z|=1\). With the compact sign in the manuscript and the common normalization removed, the scalar response is

\[
 H(z)=(1+z/4)^{-3}.
\]

The denominator never vanishes. If \(H(z)=H(w)\) then

\[
 (z-w)[48+12(z+w)+z^2+zw+w^2]=0.
\]

The nonconstant terms inside the bracket have total norm at most \(27\), so \(z=w\).
Consequently the full complex response separates every phase. Taking only the magnitude would identify conjugate phases.

Fix \(n>1\), a modulus \(r>1\) coprime to \(n\), and a primitive \(r\)-th root \(\zeta\). The higher modes have indices \(1,n,n^2,\ldots\bmod r\). Their first return satisfies

\[
 H(\zeta^{n^k})=H(\zeta)
 \iff r\mid n^k-1
 \iff \operatorname{ord}_r(n)\mid k.
\]

[PrimeCompactKernel.lean](PrimeCompactKernel.lean) formalizes the chart action, separation, exact order test and a second proof of the complete AKS decision through the kernel. This is a statement about this affine circle. It uses no global positivity or spectral continuation hypothesis. Arithmetic supplies the long orbit, while the kernel preserves its return times.

## 2. Finding the order for every input

Put \(L=\lfloor\log_2 n\rfloor+1\), \(D=(2L+1)^2\), \(E=4(L+D^2)\), and \(R=2L(E+D^2)\).
The bounded search finds \(1<r\le R\) with \(\gcd(n,r)=1\) and \(\operatorname{ord}_r(n)>D\).
The computation uses modular multiplication and a gcd, never complex approximations.

For existence, set \(m=R/2\). The integer
\(P=n^E\prod_{k=1}^D(n^k-1)\) satisfies \(0<P<2^m\le {2m\choose m}\).
The binomial coefficient has a prime power divisor at most \(2m\) missing from \(P\).
Its exponent is at most \(E\), since \(R\le E^2\le2^E\). Its underlying prime cannot divide \(n\). The missing prime power therefore works as a modulus. See [PrimeUniversalOrder.lean](PrimeUniversalOrder.lean) and [PrimeOrderSearch.lean](PrimeOrderSearch.lean).

The long orbit exists for composites too. For example, the search returns \(r=367\) for \(341\), with period \(366\) and threshold \(361\). The order condition alone cannot establish primality.

## 3. What rules out composites

The core algorithm rejects perfect powers using integer bisection. It tests possible divisors through \(\min(r,\lfloor\sqrt n\rfloor)\), accepting if the square root has been covered and no divisor was found. Otherwise it checks, for \(0\le a<r\),

\[
 (X+a)^n=X^n+a\quad\text{in}\quad
 (\mathbb Z/n\mathbb Z)[X]/(X^r-1).
\]

The ring is implemented by cyclic convolution on vectors of length \(r\). Primes pass by Frobenius. For soundness choose any prime factor \(p\) of a surviving input, only inside the proof. Then \(p>r\). Reducing the congruences into a field of characteristic \(p\) and evaluating all the characters gives

\[
 (\zeta+a)^{n^i p^j}=\zeta^{n^i p^j}+a .
\]

The proof in characteristic \(p\) uses a primitive root in an algebraic closure. The complex and finite-field calculations share the same modular exponent indices.

Let \(T\) count the distinct \(n^i p^j\bmod r\). If \(n\) is not a power of \(p\), two distinct integer exponents \(u<v\le n^{2\lfloor\sqrt T\rfloor}\) collide modulo \(r\).
Products of subsets of \(T-1\) distinct shifts yield \(2^{T-1}\) distinct roots of \(X^v-X^u\). Distinctness follows by interpolation at the \(T\) orbit points. Thus

\[
 2^{T-1}\le v\le n^{2\lfloor\sqrt T\rfloor}<2^{T-1},
\]

a contradiction, since \(T>D\). Only a prime power can survive, and the initial exact-power check removes every exponent above one. See [PrimeOrbitContradiction.lean](PrimeOrbitContradiction.lean), [PrimeCyclicSoundness.lean](PrimeCyclicSoundness.lean), and [PrimeDeterministic.lean](PrimeDeterministic.lean).

The decision is [equivalent to the page 20 comparison](PrimePageTwentyAKS.lean). It uses a different, efficiently powerable polynomial. The proof does not give a fast evaluator of the full original coprimality spectrum.

## 4. What the speed bound covers

* Each power search bisects at most \(L\) times. Intermediate integer powers have at most \(L^2+1\) bits.
* The order scan has at most \(R\) candidate moduli and \(D\) modular steps per candidate.
* The convolution counter is part of the [running code](PrimeCyclicCompute.lean). At most \(2\lfloor\log_2 n\rfloor\) convolutions occur per shift. There are at most \(r\) shifts and \(r^2\) coefficient products per convolution. Lean bounds the entire batch by \(2LR^3=O(L^{16})\) coefficient products.
* The wrapper rejects base-two Fermat failures and uses direct trial division when \(\lfloor\sqrt n\rfloor\le L^4\). A passing Fermat check is never accepted on its own.

These are polynomial arithmetic bounds. The resulting polynomial bit-time argument uses the standard costs of integer operations. Lean does not certify a machine-level runtime or a competitive benchmark for large primes. Large full batches can be expensive.

## Reproduce

The standalone package pins Lean 4.29.1 and mathlib 4.29.1. With Lean and Lake available, run from the extracted directory.

```sh
lake exe cache get
lake build
lake env lean --run PrimeAKSTests.lean
lake env lean --run PrimeAKSRun.lean -7 0 2 341 561 65537 1000000007
```

In the research workspace, the checker also audits each reported axiom dependency.

```sh
python3 -B check_compact_prime.py --aks-only --test-aks --numbers 341 561 65537
```

The executable tests compare the wrapper against Lean's reference predicate through 10,000 and the core through 1,024. These small inputs take shortcuts. The tests separately exercise full cyclic batches at small auxiliary moduli and a single shift at a 127-bit input. Independent Python-FLINT evaluation of the same congruences passed all 2,213 shifts at 6,000,011 and rejected 16,016,003 at shift 1 with modulus 2,423. Those last two checks exercised the polynomial arithmetic outside Lean.
