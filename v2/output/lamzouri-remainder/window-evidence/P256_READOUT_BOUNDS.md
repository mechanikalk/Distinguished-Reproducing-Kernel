# What two Fourier modes recover

**The signed compact-dual parameter has a three-operation inverse on the Fourier image.** Lean verifies it for every point and any nonzero projective scale. The complete map from a scalar to a Fourier point also has a unique inverse on its image. Its efficient evaluation remains unresolved. The proofs below bound two specific classes of scalar formulas.

## Which quantity is encoded?

Write $p$ for the coordinate modulus and $n$ for the order of $G$ on [NIST P-256, SP 800-186 §3.2.1.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21). Use the [project parameters](PrimeCurveModes.lean) and the following composition.

$$
k \in \mathbb Z/n\mathbb Z
\longmapsto P=[k]G
\longmapsto t(P)
\longmapsto (1,t,\ldots,t^{69})
\longmapsto [V_0:\cdots:V_{69}].
$$

For the identity $O$, $t(O)=0$. For finite points with canonical integer representatives $x,y$, the [signed parameter](PrimeDirectCode.lean) is $t(P)=\pm(1+x+x^2)^{-3}$ in $\mathbb Q$, with positive sign if $y<p-y$. The [Fourier code](PrimeSeventyCode.lean) chooses the representative

$$
V_j=\sum_{r=0}^{69}t^r\zeta^{jr},\qquad \zeta=e^{2\pi i/70}.
$$

The theorem **unique_label** in [PrimeReadoutInteger.lean](PrimeReadoutInteger.lean) proves that each encoded point has exactly one residue label. The index $r$ in the Fourier sum counts powers of $t$. Undoing that sum returns those powers. The separate task of finding the label of $P$ is the elliptic-curve discrete logarithm. Because the code can be formed from the public point, an efficient full inverse would also evaluate that logarithm, assuming compatible exact input representations.

## A short exact formula

Only two modes are needed. Since $\zeta^{35}=-1$, grouping adjacent terms gives

$$
S=\sum_{i=0}^{34}(t^2)^i,\qquad
V_0=(1+t)S,\qquad V_{35}=(1-t)S.
$$

Here $S\ge 1$ because $t$ is rational. For every representative $v=cV$ with $c\ne0$, the sum $v_0+v_{35}=2cS$ is nonzero. Consequently

$$
\boxed{\displaystyle \frac{v_0-v_{35}}{v_0+v_{35}}=t(P).}
$$

This also holds for $t=0$ and $t=\pm1$. Theorems **two_modes** and **tag_formula** in [PrimeReadoutPair.lean](PrimeReadoutPair.lean) verify the identity, regularity, four input occurrences and depth two. The three operations are exact complex arithmetic operations. This count makes no assumption about the bit cost of representing the inputs.

For example, the label of $G$ is $1$, while the signed parameter of $G$ has magnitude at most $2^{-1524}$. Both quantities uniquely identify the point. The formula above returns the latter.

## What a single exact formula would require

The following bounds use the fixed representative $V$. A quotient $A(V)/B(V)$ has degree parameter $d=\max(\deg A,\deg B)$ for multivariate total degree. Its denominator must be nonzero at all required inputs. Constants may be arbitrary complex numbers.

| Required output | Required inputs | Necessary bound |
|---|---|---|
| Least nonnegative scalar $u(k)$, polynomial only | All $k$ | $69d\ge n-1$ |
| Least nonnegative scalar $u(k)$, quotient | All $k$ | $138d\ge n-1$ |
| Phase $\xi^k$ for a primitive $n$th root $\xi$, quotient | All nonzero $k$ | $207d\ge n-1$ |

Each Fourier coordinate has degree at most 69 in $t$. [Substitution](PrimeReadoutDegree.lean) gives polynomials $P(t),Q(t)$ of degree at most $69d$ representing the numerator and denominator.

**Integer labels.** Opposite nonzero labels sum to $n$, and the signed parameter changes sign. Hence

$$
P(t)Q(-t)+P(-t)Q(t)-nQ(t)Q(-t)
$$

vanishes at the $n-1$ distinct nonzero parameters. At zero its value is $-nQ(0)^2\ne0$, since $u(0)=0$. Counting roots proves the bound. If the identity is handled separately, the proof yields a weaker conclusion. Below the degree threshold the denominator must vanish at zero or the formula must take the value $n/2$ there. See [the parity argument](PrimeReadoutParity.lean) and [nonzero_extension](PrimeReadoutFormula.lean).

**Phase labels.** This argument also covers a domain excluding the identity. For odd $m$, a [field automorphism](PrimeReadoutConjugate.lean) of $\mathbb C$ fixing $\mathbb Q$ sends every $m$th root of unity to its square. Reduce $P/Q$ to coprime terms. Since the parameters are rational, the polynomial

$$
\sigma(P)Q^2-\sigma(Q)P^2
$$

vanishes wherever the output is an $m$th root. If it vanished identically, coprimality would force $P^2\mid\sigma(P)$ and $Q^2\mid\sigma(Q)$. Degrees would then force a constant output. For a nonconstant assignment on $M$ distinct inputs, root counting gives $M\le207d$. Apply this with $m=n$ and $M=n-1$. See [phase_bound](PrimeReadoutPhase.lean) and [phase_on_subset](PrimeReadoutFormula.lean).

**Cost model.** The [expression trees](PrimeReadoutDepth.lean) use binary addition, subtraction, multiplication and division with every divisor nonzero on the domain. For $L$ input occurrences and depth $h$, the resulting quotient satisfies $d\le L\le2^h$. Constants contribute zero occurrences. In [PrimeReadout.lean](PrimeReadout.lean), **integer_tree_size** and **phase_tree_size** prove $L>2^{248}$ and $h\ge249$ on their respective domains.

Repeated subexpressions are counted each time they occur. For instance, repeated squaring can attain degree $2^h$ with just $h$ multiplications when intermediate results are shared. The size bound gives no corresponding lower bound on the number of distinct operations in such a program. It also leaves open algorithms with branches, rounding, modular arithmetic or tables.

## Symmetry and precision

* **Negation.** The half-period shift $j\mapsto j+35$ implements negation. [Relabeling](PrimeReadoutSymmetry.lean) the pairs $\pm2$ and $\pm3$ by exchanging them preserves injectivity, the entire image, the labels at $0$ and $1$, and the half-period rule. These properties alone do not determine the labeling. This exchange need not preserve addition. The original fixed map still has unique labels.
* **Absolute error.** For the chosen unscaled vectors, both $G$ and $-G$ lie within $2^{-1517}$ of the all-ones vector in every coordinate. The [precision proof](PrimeReadoutPrecision.lean) uses $|V_j-1|\le70|t|$ and $|t(G)|\le2^{-1524}$. Theorem **no_robust_readout** rules out a guaranteed correct decoder for all nonzero labels under arbitrary coordinate errors smaller than this tolerance. The exact symbolic representations remain distinct.

## Verification

The archive contains the local Lean sources, the Lake manifest, build log and SHA-256 checksums. Lean and mathlib are pinned to 4.29.1. From the extracted ReadoutBounds directory, run

~~~sh
lake exe cache get
lake build
~~~

The build treats warnings as errors. The theorem audits are emitted by Lean during the build. The project depends on mathlib and the included local modules. It contains no private-key recovery implementation.
