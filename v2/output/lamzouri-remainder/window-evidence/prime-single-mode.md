# A single Fourier decision for the page 20 polynomial

For the polynomial in the deterministic congruence in *primes_sriram.pdf*, put

\[
 f_n(X)=\sum_{0\le k<n,\ (k,n)=1} X^k,\qquad Q_n(X)=\sum_{1\le k<n}X^k .
\]

For odd \(n>1\), choose a primitive \(n\)-th root \(\zeta\) and any integer \(B\) with
\(\lfloor\sqrt n\rfloor\le B<n\). The main equivalence in
[PrimeSingleMode.lean](PrimeSingleMode.lean) is

\[
 n\text{ prime}\iff f_n(\zeta^{B!})=-1
 \iff f_n(\zeta^{B!})=Q_n(\zeta^{B!}) .
\]

This uses the ordinary finite cyclic group of the page 20 construction.
It requires no identification of that group with the full Gaussian compact dual.

## Why this mode works

If \(n\) is prime, \(B!\) is a unit modulo \(n\), and the sum is geometric.
If \(n\) is composite, it has a prime factor at most \(B\). The sampled root
then has order \(d<n\) dividing \(n\). Reduction from the units modulo \(n\)
onto the units modulo \(d\) has equal fibers of size \(\varphi(n)/\varphi(d)>1\)
for odd \(n\). Thus the sum is a multiple of this integer by an algebraic
integer, and cannot be \(-1\). If the mode wraps to zero, the two polynomials
evaluate to \(\varphi(n)\) and \(n-1\). See [PrimeModeObstruction.lean](PrimeModeObstruction.lean).

The decision is equivalent to \(\gcd(n,B!)=1\). For \(n\ge5\), let
\(s=\lfloor n^{1/4}\rfloor+1\) and \(B=s^2\). Then

\[
 B!\equiv\prod_{j=0}^{s-1} P_s(sj)\pmod n,\qquad
 P_s(X)=\prod_{i=1}^{s}(X+i)\in(\mathbb Z/n\mathbb Z)[X].
\]

The program uses a balanced product tree and multipoint evaluation.
This is the [Pollard–Strassen approach described by Costa and Harvey](https://www.ams.org/mcom/2014-83-285/S0025-5718-2013-02707-X/S0025-5718-2013-02707-X.pdf#page=2).
The usual fast-arithmetic cost \(\widetilde O(n^{1/4})\) is exponential
in input bit length. Lean proves the identities and logical tests. The
runtime bound and the Python implementation are outside the Lean proof.

## When the input has more structure

**Mersenne.** For \(n=2^p-1,\ p\ge3\), the same decision is equivalent to
\(s_{p-2}=0\) with \(s_0=4,\ s_{i+1}=s_i^2-2\bmod n\).
[PrimeMersenneRecurrence.lean](PrimeMersenneRecurrence.lean) uses mathlib's
[Lucas–Lehmer theorem](https://www.mersenne.org/various/math.php) and records the
reciprocal pair \(2\pm\sqrt3\) whose exponents double at each step.
If \(p\) is an odd prime, the mode also works with \(B!\) replaced by the
product of all \(2pj+1\) in \([2,\lfloor\sqrt n\rfloor]\), since all prime
factors of \(n\) have this form. The recurrence avoids forming that product.

**One Solinas family.** Write \(t=2^b,\ N=t^2-t+1,\ b\ge2\). Odd \(b\)
gives a multiple of three larger than three. For even \(b\),

\[
 N\text{ prime}\iff(t+1)^{(N-1)/2}\equiv-1\pmod N.
\]

For necessity, \(t+1\equiv1\bmod4\), \(N\equiv3\bmod(t+1)\), and
\(t+1\equiv2\bmod3\). Jacobi reciprocity gives
\(\left(\frac{t+1}{N}\right)=\left(\frac{3}{t+1}\right)
=\left(\frac{2}{3}\right)=-1\). Apply Euler's criterion when \(N\) is prime.
For sufficiency, the exponentiation forces \((t+1)^{t-1}\) to have order
\(t\) modulo every prime divisor of \(N\). Each such divisor exceeds
\(t>\sqrt N\), which proves primality by [Proth's criterion](https://arxiv.org/pdf/1306.4562#page=1).
Equivalently, start at \((t+1)^{t-1}\) and square \(b-1\) times.

[PrimeSolinasWitness.lean](PrimeSolinasWitness.lean) proves the witness formula.
[PrimeSolinas.lean](PrimeSolinas.lean) connects it to the chosen Fourier decision,
also proves that base 7 works if \(3\nmid b\), and verifies a concrete certificate
for \(2^{64}-2^{32}+1\). A sparse binary representation alone does not ensure
this order bound for other [generalized Mersenne forms](https://arxiv.org/abs/1108.3054).

| Input | Computation | Last residue | Decision |
|---|---|---:|---|
| \(2^7-1=127\) | Lucas–Lehmer | 0 | Prime |
| \(2^{11}-1=2047\) | Lucas–Lehmer | 1736 | Composite |
| \(2^8-2^4+1=241\) | \(17^{120}\) | 240 | Prime |
| \(2^{12}-2^6+1=4033\) | \(65^{2016}\) | 3442 | Composite |
| \(2^{64}-2^{32}+1\) | \((2^{32}+1)^{(N-1)/2}\) | \(N-1\) | Prime |

## Other compressions

An arbitrary fold modulo \(X^r-1\) retains the decision over the integers
because evaluating at one gives the missing coefficient count \(n-1-\varphi(n)\).
For auxiliary prime orders \(r\), equality at a primitive root implies this count
is divisible by \(r\), since \(\Phi_r(1)=r\). Distinct orders with product at least
\(n\) suffice. Choosing efficient moduli still leaves the cost of obtaining the samples.
See [PrimePolynomialCompression.lean](PrimePolynomialCompression.lean).

For odd \(n>1\), the canonical degree \(<n\) polynomial also satisfies
\(2f'_n(-1)=\prod_{p\mid n}(1-p)\), equal to \(1-n\) exactly for primes.
The derivative uses the polynomial before any fold. On a product \(n=pq\)
of distinct odd primes, exact evaluation gives \(p+q=n+1-2f'_n(-1)\) and hence
the factors. See [PrimeMomentCriterion.lean](PrimeMomentCriterion.lean).

## Local comparison

The table gives median microseconds per decision over five runs on this machine
using Python 3.13 with python-flint 0.8.0. Each general run called
`gcd(n, factorial_frequency(n)) == 1` once, and each structured run averaged
500 calls to `is_prime(n)`. Both paths returned the same decision in every row.
These timings compare only the two implementations here.

| Input | General blocks (µs) | Structured (µs) |
|---|---:|---:|
| 2³¹ − 1 | 550 | 2.89 |
| 2³⁷ − 1 | 1,792 | 3.65 |
| 2⁶¹ − 1 | 285,428 | 7.20 |
| 2¹² − 2⁶ + 1 | 7.04 | 0.66 |
| 2³² − 2¹⁶ + 1 | 593 | 3.41 |
| 2⁶⁴ − 2³² + 1 | 913,532 | 8.54 |

## Reproduce from this directory

Use the project's Lean toolchain and python-flint for the general fallback and tests.
The two structured branches use only Python's integer operations.

```sh
python3 -B check_compact_prime.py --primality-only
PYTHONPATH=runtime python3 -B -m unittest -v test_prime_single_mode
PYTHONPATH=runtime python3 -B prime_single_mode.py 127 2047 241 4033 18446744069414584321
```
