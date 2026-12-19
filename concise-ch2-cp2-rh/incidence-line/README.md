# The internal critical line from simultaneous comparisons

[The proof from the datum](RHIncidenceLine.lean#L61) starts with one positive entry and the [two local return equalities](../polarization/README.md#the-two-equalities). It constructs the unit and both faces, and works at every recovered unit. The finite line conclusion is

$$
s+s^*=1.
$$

There are three distinct claims.

1. [Location](RHIncidenceLine.lean#L61). An arbitrary relation between two tables of points on finitely many tested coordinates has the same line restriction for the crossed comparison below. The proof for intervals works even for two different strings.
2. [Identification inside the development](RHIncidenceReturn.lean#L67). Fix the turn, the parameter and the endpoint. A zero of the earlier finite prime trace is equivalent to a stationary trial on two copies of one string, with zero outer endpoints and a nonzero value at the join.
3. [Existence](RHIncidenceLine.lean#L28). Every internal Gaussian prime supplies such a trial. The [closed example](RHIncidenceLine.lean#L117) exhibits the prime $1+i$ and its norm two.

All equalities of points mean agreement of comparison rows. The graph comparison is a specified observable of the recovered geometry. The implication for the line is independent of which relation is tested. The exact correspondence with the earlier trace needs the repeated string and visibility at the join. No assertion is made that every possible observable has this zero set or that any external zero is represented.

## The simultaneous comparison

Take the complement $a$ and difference $d$ given by $s+a=1$ and $a+d=s$. Thus $d=2s-1$. Write the pairing decoded from both faces as $\langle x,y\rangle$, linear in its first argument.

The [whole-column condition](RHIncidenceColumns.lean#L26) says that the transported column $u$ must give precisely the readings of $x$ at the multiplied arguments,

$$
\forall y,\qquad \langle y,u\rangle=\langle py,x\rangle .
$$

The recovered pairing separates points as rows. Consequently $u=p^*x$ is [the unique answer](RHIncidenceColumns.lean#L32). The equality test itself contains no adjoint. The [edge equivalence](RHIncidenceColumns.lean#L66) permits evaluating the entire test by column equalities for both $p$ and $d$.

For any relation $R$ between tuples of points, use the paired readings

$$
B_d((x,r),(y,t))=\sum_j \left(\langle r_j,t_j\rangle+
                                 \langle d x_j,d^*y_j\rangle\right).
$$

A [null observation](RHGraphPair.lean#L63) is a member $(x,r)$ of $R$ with some nonzero $x_j$, giving zero against every member $(y,t)$ of $R$. This definition includes no recurrence, eigenvalue location, linearity requirement or sign assumption. The two occurrences of $d$ give $d^2$ by adjunction.

Testing the member against itself gives

$$
0=A+d^2 M,\qquad A=\sum_j N(r_j)\geq 0,\qquad M=\sum_j N(x_j)>0.
$$

The recovered order makes $d^2$ self-adjoint. So $d(d+d^*)=d^2+N(d)$ is also self-adjoint. If $d+d^*\ne0$, cancellation would make $d$ self-adjoint. Both terms of $A+d^2M$ would then be nonnegative and both would have to vanish. This forces $d=0$, contradicting $d+d^*\ne0$. Hence $d+d^*=0$, which is exactly the line. [Lean's argument](RHGraphLine.lean#L40) includes the case $A=0$.

[The converse for the union over relations](RHGraphLine.lean#L83) realizes every point of the line using the graph of multiplication by $d$ on one coordinate. This graph can vary with $s$. The converse does not assert that every point of the line is a prime-trace zero.

## The prime comparison

The indices of a [string](RHWeakString.lean#L34) are immediate inclusions of paired images. Starting with the unit, the equation $pq=b$ at a cover from $q$ to $b$ determines the [prime quotient](RHWeakCover.lean#L26) up to row equality. For vertex values $x_0,\ldots,x_m$ put

$$
(Dx)_j=x_{j+1}-p_j^*x_j.
$$

This is the discrepancy between the next column and the current column evaluated at the multiplied arguments. The [edge comparison](RHWeakEdge.lean#L27) is the corresponding summand of

$$
B_d(x,y)=\sum_{j=0}^{m-1}
\Bigl(\langle(Dx)_j,(Dy)_j\rangle+\langle d x_j,d^*y_j\rangle\Bigr).
$$

[Joining forms](RHWeakBoundary.lean#L26) sums the terms using the same test value at a shared vertex. A trial is stationary if its sum vanishes for every test with both exterior values zero. No update of a pair of numbers occurs in this definition.

On any two intervals, take a trial with blank outer values and a nonblank join. Its own values supply an allowed test, with $M>0$ witnessed at the join. [The direct interval proof](RHWeakLine.lean#L87) builds this test by induction on the strings and applies the same scalar argument as the general graph proof. The lengths, factors and orientations of the two intervals can differ.

## Why the old feedback appears

Represent an interval's test values by the difference of its two boundary readings. On a single edge with trial values $x,y$ and test values $\xi,\eta$ this says

$$
\langle h,\xi\rangle+B_d((x,y),(\xi,\eta))=\langle j,\eta\rangle.
$$

[Every edge admits this representation](RHWeakEdge.lean#L81). Testing each endpoint separately [forces](RHWeakEdge.lean#L99)

$$
j=y-p^*x,\qquad p j=h+d^2x.
$$

When intervals meet, the shared test value is arbitrary. Testing the unit there [forces equality](RHWeakBoundary.lean#L88) of the two boundary rows. This is the source of the feedback. The argument also proves the converse by adding the interval forms.

Write $U=qx$, $H=qh$, $Y=by$, $J=bj$, where $b=pq$. In these coordinates the [same equations](RHWeakAction.lean#L28) become

$$
J=H+d^2U,\qquad Y=N(p)U+J .
$$

That recovers the recurrence previously used to compute the trace. The two inductions take [a string to columns](RHWeakColumns.lean#L26) and [columns back to a string](RHWeakColumns.lean#L65) on the same inclusions.

## Why the midpoint matters

Run the same string twice starting at zero and denote the midpoint and final values by $x,y$. Write $q$ for the endpoint product of one traversal and $\tau$ for its trace. The [identity](RHWeakDouble.lean#L45)

$$
x\tau=q y
$$

requires no division by the midpoint. A blank final value and a nonblank midpoint imply zero trace. Conversely at zero trace use the unit initial boundary reading. If the midpoint vanished, the first pass would force $d^2$ to be real. The second column would be real, its upper entry zero, and the positive determinant would equal the negative of a real square. [This is impossible](RHWeakColumns.lean#L119). The [same-string theorem](RHWeakDouble.lean#L81) thus loses no trace zeros. The [endpoint theorem](RHIncidenceReturn.lean#L48) allows all orders and all names of the blank output.

For $p=1+i$ the single-edge trace is $3+d^2$. On the doubled interval, the trial $(0,1,0)$ has zero pairing with every test $(0,\xi,0)$ when $d^2=-3$. At that same parameter the **two-edge** trace of $(p,p)$ is $-4$. Its doubled interval still admits the stationary trial $(0,1,0,i,0)$, but this trial vanishes at the join. Requiring visibility at the join removes such extra modes from the equivalence.

## Verification and scope of the audit

The [replay log](../verification/incidence-line/replay.txt) contains the axiom reports for all 54 new theorems and 13 definitions. The [inventory](../verification/incidence-line/summary.json) covers 6,713 declarations, with 58 additional recursors generated in an empty Lean kernel. It records 5,305 entire theorem statements, including their hypotheses. The kernel rejected a deliberately corrupted proof of `incidence_line`.

| Statement | Theorem dependencies including the statement | What the checker verifies |
|---|---:|---|
| `incidence_line` | 2,790 | Same input as `polar_select`. No old transfer, energy theorem, trace or Casimir. |
| `incidence_column_return` | 2,717 | Same input. The defining test for column reproduction contains no adjoint. |
| `incidence_trace_return` | 2,853 | Same input. Both directions of the trace identification and the direct line result. |
| `incidence_model` | 5,235 | No outer arguments. Includes the constructed example. |

The direct line result and the comparison with the earlier trace are checked separately. The latter uses the old column algebra and the first-pass energy balance to prove midpoint visibility. It has no dependency on the previous line theorem or on the previous construction of trace zeros. The general results have no `Nat` dependency. The constructed example uses inductive natural numbers.

The verifier compares the 3,266 entries of the original selection proof with the earlier ledger. It checks source hashes, argument lists, and proof dependencies. The replay recompiles 95 files against the [prepared base and proof data](../polarization/README.md#verification) using the existing [direct four-cycle patch](../audit/direct-cycle.patch) only in a temporary directory. The trusted foundation includes the Lean kernel and its type theory. No Mathlib or declared Lean axiom is required.

Run these commands from the RH directory for the saved inventory and regression tests.

~~~sh
python3 -B incidence-line/check_incidence.py
python3 -B incidence-line/test_incidence.py
~~~

With the prepared base, `python3 -B incidence-line/check_incidence.py --replay` repeats the kernel check using one guarded Lean process at a time with a 9,536 MiB limit.
