# One object and its radial coefficients

[Start with the native theorem](RHZonalOrbit.lean#L66). Its only proposition input is the contact datum on \(Q\). The conclusion names **one** table \(K\). Every occurrence of the second face is computed by applying the previously proved duality operation to \(K\). The [stored statement](RHZonalOrbit.lean#L62) includes the shared geometry, the result of restarting from either face, transport under change of marks, and the complete family of polynomial bands.

## What is fixed

The upstream scale relation is \(S(z,b,a)\) given by \(a=(1+z)^3 b\). In the [restart theorem](RHZonalRestart.lean#L43), the forward reading takes \(b=1\). The opposite reading reverses the pairing and takes \(a=1\). When that inverse fails, the table returns zero. The dual of the dual agrees entry by entry with the original table.

| Change | What the proof preserves |
| --- | --- |
| Reopen the contacts of either face | The [same named unit, origin, projective measurements, counts, labels and coefficients](RHZonalRestart.lean#L25). |
| Use a different admissible marked realization of the same \(Q\) | The [orbit proof](RHZonalOrbit.lean#L37) produces a symmetry matching the marks. **Every** matching symmetry carries both tables, their output labels and the entire coefficient graph. Equality here is after transport. |
| Enumerate a finite count interval in a different order | Summing the identity matrix by rows or columns gives the [same count](RHZonalEnumeration.lean#L43). No order is given as an input. |
| Allow several values of a response at the same index | [Uniqueness](RHZonalUnique.lean#L24) follows from the two origin readings and the formal equation. |

The [reverse implication](RHZonalOrbit.lean#L76) rereads the stored shared geometry and recovers the datum. A list of polynomial coefficients by itself is not asserted to recover the datum.

## From measurements to the radial expression

Write \(s=\langle x,x\rangle\), \(D=1+\varepsilon s\). The signed [quadrance reading](RHZonalCoordinate.lean#L20) gives
\[
Dq=\varepsilon s,\qquad Dt=1,\qquad q+t=1.
\]
On any two regular inputs the [exact difference](RHZonalDifference.lean#L44) is
\[
q'-q=\varepsilon t t'(s'-s).
\]
It holds even for equal inputs. The product defining the divided difference specializes to \(h=\varepsilon t^2\) on the diagonal. No subtraction of nearly equal machine numbers, small-angle estimate or trigonometric calculation is involved.

The [metric calculation](RHZonalSymbol.lean#L65) reads the determinant \(m=t^3\) and the inverse metric on \(x\), which is \(D^2x\). It gives
\[
 s m=q h,\qquad
 S_{\rm rad}=sD^2 h^2=\varepsilon q(1-q),\qquad
 \varepsilon q S_{\rm rad}=q^2(1-q).
\]
The origin calculation extends to a [compact chart](RHZonalCoordinate.lean#L75) away from the orthogonal locus and to the [whole ball](RHZonalCoordinate.lean#L84) on the opposite face. A point need not come with a selected motion taking it to a chart.

**Where a mathematical construction enters.** The geometry fixes the displayed radial weight and symbol. We form their formal divergence and study its normalized eigenresponses,
\[
 -\partial_X\!\left[X^2(1-X)\,\partial_X F\right]=\lambda X F .
\]
Here \(X\) is the formal quadrance variable. [ZFlux](RHZonalFlux.lean#L24) expresses the coefficient of \(X^{j+1}\) using adjacent derivative readings \((j+1)a_{j+1}\) and \(j a_j\). The [algebraic equivalence](RHZonalFlux.lean#L29) gives
\[
 (j+1)(j+2)a_{j+1}=(j(j+2)-\lambda)a_j.
\]
[ZResponse](RHZonalFlux.lean#L66) requires that the zeroth reading reproduce the two origin entries. The [unit theorem](RHZonalFlux.lean#L72) forces \(a_0=1\). The coefficient graph is constructed and proved to be the only total graph obeying that law. This does **not** classify all invariant operators. The metric calculation and the formal divergence calculation are separate proofs in the native result. A claim that exact return itself singles out divergence among all operations would need a further argument.

## Two ways to recover the same label

For every internal count \(n\), independently count the cells of the square grid on \([0,n]\) and remove one unit. Alternatively ask which parameter permits an exact degree-\(n\) response. The [two tests agree](RHZonalGrid.lean#L61). Their common answer is
\[
 \lambda_n=(n+1)^2-1=n(n+2).
\]
The proof never chooses a preferred \(n\). Each level determines one label and one coefficient graph. Conversely, [a single zero coefficient](RHZonalTermination.lean#L85) forces one such label and a zero tail. Every coefficient through degree \(n\) is nonzero.

The [factorial identity and its converse](RHZonalFactorUnique.lean#L77) use only count products,
\[
 a_j\,j!(j+1)!=(-1)^j
 \prod_{k=0}^{j-1}(n-k)\prod_{k=0}^{j-1}(n+2+k),\qquad 0\le j\le n.
\]
A [common nonzero denominator](RHZonalClear.lean#L33) clears the entire sequence to signed counts. The [first three coefficient lists](RHZonalFirst.lean#L78) give \(1\), \(1-\tfrac32 X\) and \(1-4X+\tfrac{10}3X^2\). The equalities in Lean are expressed by sums and products.

## The separate arithmetic comparison

Only [after reading back the native result](RHZonalReturn.lean#L24) do we compare the full family with complementary scalars \(s+t=1\). Here \(s\) now denotes one part of the split. The [square identity](RHZonalSplit.lean#L23) gives
\[
 c+1=(s-t)^2,\qquad c=-4st.
\]
The [first coefficient](RHZonalCasimir.lean#L26) reads \(2a_1=-c\). [Two parameters](RHZonalReflection.lean#L23) have the same first coefficient exactly when they agree or sum to the unit. Thus the response remembers the unordered split.

For **every nonreal** \(s\) the normalized formal response has **no zero coefficient**. Indeed termination would give \(c=n(n+2)\), hence \((s-t)^2=(n+1)^2\). Either sign forces \(s\) real. This [excludes finite polynomial termination](RHZonalCasimir.lean#L85) even at a nonreal critical parameter. It says nothing about zeros of a different trace, or zeros of a function evaluated at a point.

The [adjoint test](RHZonalReflection.lean#L68) for nonreal \(s\) is exact,
\[
 a_1^*=a_1
 \quad\Longleftrightarrow\quad
 (\forall j,\ a_j^*=a_j)
 \quad\Longleftrightarrow\quad
 s+s^*=1 .
\]
The [comparison statement](RHZonalSplit.lean#L42) also produces nonreal parameters on and off this locus. Neither example is asserted to be a zeta zero. Existence and uniqueness of a formal response therefore do not establish the adjoint test. What remains for RH is a construction which makes the arithmetic zero condition force that test or another sufficient return property of the same response. No zeta predicate enters this proof.

## Rechecking

Run `python3 -B audit/check_zonal.py` from the package directory with the [pinned setup](README.md#verification-of-both-branches). The checker uses one guarded Lean process at a time. Run `python3 -B audit/check_zonal.py --inventory` to inspect the saved results without Lean.

| Replay | Declarations | Theorems | Outer proposition inputs |
| --- | ---: | ---: | --- |
| Native forward theorem | 3,507 | 2,836 | Contact datum |
| Forward theorem with arithmetic comparison | 3,535 | 2,860 | Contact datum |
| [Constructed model](RHZonalReturn.lean#L39) with recording rule | 6,675 | 5,113 | None for the model |

These are overlapping dependency closures. The fresh trust-zero kernel rejected a corrupted proof, generated 80 extra recursors in the combined replay and checked 5,113 theorem recordings with their binders retained. All 111 new theorems and 18 definitions occur in the model closure. The collector excludes axioms, unsafe declarations, proof holes and Mathlib. The forward closures have no Lean natural numbers. The separate constructed carrier uses core natural numbers. This is a result about Lean proof dependencies, with Lean's logic and kernel still in use.

The [declaration inventory](verification/zonal/inventory.tsv) distinguishes the native, comparison and model stages. The [replay totals](verification/zonal/totals.json) include source hashes. The [nine manuscript comparisons](scope/zonal.tsv) are an addendum to the original scope ledger. They do not change the historical proof status of external analytic statements.
