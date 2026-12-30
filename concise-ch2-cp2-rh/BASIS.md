# Zonal polynomials from the selected comparison

The [entry theorem](basis/RHBasisClosure.lean#L38) uses the [point comparisons](SHARED-TESTS.md). One compact table determines its partner. The proof recovers the origin, powers, counts, coefficients and product weights at the same unit. Its only proof argument is the point criterion. The [converse](basis/RHBasisClosure.lean#L64) reads the archived datum back from the stored object. The [existence theorem](basis/RHBasisClosure.lean#L76) uses the separate constructed model.

The [signed zonal value](basis/RHBasisSigned.lean#L20) evaluates the band at $q=1-\eta_\varepsilon(x,y)$. When $y$ is the origin, the [radial calculation](RHZonalSymbol.lean#L65) gives $(1+\varepsilon s)q=\varepsilon s$ with nonzero multiplier, where $s$ is the self-pairing of $x$. This connects definitions 58 and 61 to finite polynomial evaluation.

## 69. Three-term recurrence

The first bands satisfy $Q_0(X)=1$ and $2Q_1(X)=2-3X$. Write $R_n=(n+1)Q_n$. For every $n\ge 2$ the [coefficient proof](basis/RHBasisRecurrence.lean#L46) gives
$$
\alpha R_n+\gamma R_{n-2}+\delta X R_{n-1}=\beta R_{n-1},
$$
where the [multipliers](basis/RHBasisFactors.lean#L52) are
$$
\alpha=(n+1)(2n-1),\quad \gamma=(n-1)(2n+1),\quad
\beta=4n^2,\quad \delta=8n^2-2.
$$
Substituting $R_n$ gives the manuscript equation
$$
(n+1)^2(2n-1)Q_n
=n\bigl(4n^2-(8n^2-2)X\bigr)Q_{n-1}
-(n-1)^2(2n+1)Q_{n-2}.
$$

For $j>0$ set $s=n+j$, $d=n-j$, $u=j(j+1)$ and let $c$ be the coefficient of $X^{j-1}$ in $R_{n-1}$. Multiplying the three coefficients at $j$ by $u$ gives, [in order](basis/RHBasisAdjacentTriple.lean#L81),
$$
-s(s+1)c,\qquad -dsc,\qquad -d(d-1)c.
$$
The [scalar identity](basis/RHBasisScalar.lean#L25) is
$$
\alpha s(s+1)+\gamma d(d-1)=\beta ds+\delta u.
$$
The [positive-degree proof](basis/RHBasisSuccessor.lean#L24) cancels only $u$, which is nonzero even when the coefficients vanish. The [constant term](basis/RHBasisScalar.lean#L77) uses $\alpha(n+1)+\gamma(n-1)=\beta n$. The [combined proof](basis/RHBasisRows.lean#L24) supplies actual coefficients for every count, including degrees above $n$.

**Denominators.** The multipliers are integers. The normalized polynomials have rational coefficients. For example the [initial computation](RHZonalFirst.lean#L27) gives $Q_2=1-4X+\frac{10}{3}X^2$. A factor of two clears $Q_1$, while $2Q_2$ still has leading coefficient $20/3$. The recurrence and the common denominator for a particular product are separate results.

## 70. Basis up to any degree

A [rational scalar](RHZonalRational.lean#L18) is a recovered value that some nonzero count multiplies to a [whole value](RHWhole.lean#L17). A [coefficient vector](basis/RHBasisCore.lean#L22) has exactly one rational value at each index in its interval. For every cutoff $L$, the [solver](basis/RHBasisOrder.lean#L83) proves the [existence and uniqueness](basis/RHBasisSolve.lean#L21) of expansion in $Q_0,\ldots,Q_L$. It removes the highest degree using a [nonzero pivot](basis/RHBasisEntry.lean#L48), solves the smaller problem and restores the last weight. Equality of vectors refers to the interval under consideration.

## 71. Products on both faces

The [product theorem](basis/RHBasisProductLaw.lean#L47) supplies one vector of rational weights before any sign or evaluation point is specified.
$$
Q_aQ_b=\sum_{i=0}^{a+b}L^i_{a,b}Q_i.
$$
The [coefficient identity](basis/RHBasisDegrees.lean#L23) holds at every count, including those above $a+b$. The [highest weight](basis/RHBasisProductLeading.lean#L48) is nonzero. The [uniqueness proof](basis/RHBasisWeights.lean#L39) allows different enumerations for all three polynomials. Reversing the factors leaves the weights unchanged.

The [evaluation proof](basis/RHBasisValue.lean#L62) identifies the bands with polynomial responses of the selected tables. [Zero padding](basis/RHBasisPad.lean#L22) and [exchange of finite sums](basis/RHBasisExchange.lean#L23) give the polynomial identity at every scalar. The [affine domains](basis/RHBasisAlgebra.lean#L40) provide $q+t=1$ for every compact pair and every pair in the open ball, with $t=\eta_\varepsilon(x,y)$. At $q$ the [signed identity](basis/RHBasisSigned.lean#L44) is
$$
Z_{\varepsilon,a}(x,y)Z_{\varepsilon,b}(x,y)
=\sum_{i=0}^{a+b}L^i_{a,b}Z_{\varepsilon,i}(x,y).
$$
The proof gives a unique value on each side without excluding orthogonal compact pairs.

## 72. One common denominator

The [clearing argument](basis/RHBasisSumClear.lean#L46) produces one positive count $M$ for each pair of bands. It proves that each $ML^i_{a,b}$ is whole and that the corresponding expansion equals the coefficient vector of $M Q_aQ_b$. No least-denominator convention is needed.

For instance, putting $a=b=1$ gives
$
40 Q_1^2 = 5 Q_0 + 8 Q_1 + 27 Q_2.
$
Both sides expand to $40-120X+90X^2$. This is an illustration by direct substitution of the initial bands. The Lean result above proves the general existence statement.

## Scope

The [comparison table](scope/basis.tsv) links the four internal results to the manuscript. They concern the algebra recovered in the solution. An identification with external real or complex scalars remains separate. The [membership theorem](basis/RHBasisClosure.lean#L23) records proofs of these statements. Its application still requires a solution and distinct names along the unit axis. The point criterion supplies them in the forward direction. Deriving that criterion from bare equality of the returned comparison remains open.

## Verification

The [empty-kernel replay](verification/basis/totals.json) checked 15,066 declarations, including 11,939 theorem statements. No axiom declaration, admitted proof or Mathlib constant occurs in the checked dependency closure. The [new inventory](verification/basis/inventory.tsv) lists 96 theorems and 18 definitions in 38 modules. The [audit](audit/check_basis.py) checks that the selection proof uses every polynomial theorem that precedes it and that it has no dependency on the existence model. It separately checks the input grammar and the proof arguments of every new theorem. The [manuscript index](verification/basis/claims.tsv) maps 169 of 198 assertions internally. The two new definition entries do not change those counts.

Run `python3 -B audit/check_basis.py --inventory` to check the saved evidence or omit `--inventory` for a serial guarded replay. Run `python3 -B audit/test_basis.py` to exercise the regression tests.
