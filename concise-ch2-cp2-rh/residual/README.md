# Prime traces from the local return equalities

[The entry theorem](RHResidualReturn.lean#L20) takes the input of [polar_select](../polarization/RHPolarSelection.lean#L46) verbatim. For every unit it supplies an origin, the selected pair of tables, a quarter turn, and the following results for every recovered turn.

* Each internal Gaussian prime gives an actual finite trace zero on the two tables.
* Every finite trace zero is nonreal and satisfies $s+s^*=1$. A trace having the zero **row** suffices.
* Every parameter approached by these roots in the recovered compact distance satisfies the same line equation. The [subsequent radius theorem](../trace-radius/RHRadiusCritical.lean#L23) also excludes a real limit.
* The theorem records these conclusions in the selected pair after proving them.

[An unconditional example](RHResidualReturn.lean#L70) realizes the prime $1+i$, its norm two, a trace zero, and the line equation. The statement quantifies over its carrier and tables. It requires no external scalar field.

## Why the scalar labels can repeat

The older [trace argument](../RHDoublePass.lean) used `DistinctAxis`, which lets one replace agreement of scalar rows by equality of the points naming them. The new argument keeps track of the rows throughout.

1. [Pull a requested output back through the motion](RHResidualCover.lean#L21). Cancellation shows that its preimage agrees with the proposed Gaussian input on every test. Gaussian membership passes across that agreement. This recovers the [prime and cover equivalence](RHResidualCover.lean#L95).
2. [Read two ratios against the same mixed entry](RHResidualEdge.lean#L41). With reciprocal points $x,y$, mixed value $A$, and ratios $t,r$, the equations are $At=N(x)$, $Ar=N(y)$ and $nr=t$. Thus $nN(y)=N(x)$. Both diagonals are positive, giving $n>0$ directly.
3. [Traverse the same two columns twice](RHResidualPass.lean#L63). For trace $\tau$ and first-pass second-column position $v$, the second-pass position is $v\tau$. The empty path has trace two. Every nonempty path supplies positive work on the second pass. At zero trace its position has the zero row.
4. [Read distance from the compact table](RHResidualLimit.lean#L21). Agreement of the measured row with the norm of the difference suffices for the [limit proof](RHResidualLimit.lean#L62). It uses the existing `TraceApproach` predicate, which allows a different finite word at every positive tolerance.

For existence, [each prime produces a reading edge](RHResidualRoot.lean#L21) using the actual two tables. [A single step](RHResidualRoot.lean#L52) has a root at $1+z+N(p)=0$. For $p=1+i$ this gives $z=-3$.

## A sharp test at a fixed parameter

Write $d=2s-1$, $z=d^2$ and $N(d)=dd^*$. For a boundary pairing $b=W+Mz$ the [exact identity](RHResidualIdentity.lean#L19) is

$$
 N(b)=(W-MN(d))^2+WM(d+d^*)^2.
$$

The proof [expands the products](RHResidualSquare.lean) using operations recovered from the table. Both summands are real squares or products of real squares. For $W>0$ and $M=0$ the first term is $W^2$, so an exact root must have positive mass. For $W,M>0$ the second term measures how far the parameter is from the line.

Let $R=(d+d^*)^2$. For every positive tolerance $y$ the [lower bound](RHResidualSharp.lean#L20) and [sharpness construction](RHResidualSharp.lean#L47) give

$$
 R<y\quad\Longleftrightarrow\quad
 \exists W,M>0,\qquad N(W+Mz)<WMy .
$$

If $y=R+u$ with $u>0$, the witnesses are $M=2$, $W=2N(d)+u$. This works at the midpoint too. No division, limit of a sequence, or completed field is required. [Arbitrarily small relative error](RHResidualLine.lean#L47) therefore characterizes the critical line for **freely varying scalar weights**.

## What is open

The constructed weights in the sharpness argument need not occur along a prime path. The path theorem supplies an energy balance and a zero test. It does not say that a small unweighted trace gives a small relative error. The finite paths here use the existing [recurrence](../RHPrimeOrder.lean#L20) and [trace](../RHColumns.lean#L31) as mathematical objects to study. Their uniqueness among possible dynamics has not been shown.

No theorem here sends a nontrivial zero of the analytic Riemann zeta function to a finite root, to a measured limit of roots, or to independently constructed small-error witnesses. Assuming such a link would change the question. The Riemann hypothesis remains open in this development.

## Verification

The [empty-kernel replay](../verification/residual/replay.txt) checked 17,225 declarations, including 13,760 theorem statements. All 26 trace and scalar theorems and 12 support theorems have empty Lean axiom lists. The checker rejected a deliberately corrupted entry proof.

The [dependency report](../verification/residual/totals.json) separates the general result from the example. The general entry theorem, prime construction, trace theorem and limit proof have no dependency on `DistinctAxis`. The separate closed example uses the older model, which proves that property internally. Its statement has no inputs.

[The replay script](replay_residual.py) checks the entry hypothesis against the local selection theorem and compares all earlier kernel records with the [polarization ledger](../verification/polarization/kernel.json.gz). It includes the twelve [support lemmas](../support-test/README.md) in a separate part of the audit. They are absent from the dependencies of the trace result.

After preparing the existing [polarization build](../polarization/README.md), run the following from the package root. The first command checks the saved inventory. The second rebuilds the additional modules in a temporary directory and writes fresh results under `.build/residual-replay` using the same single-worker memory guard.

```sh
python3 -B residual/replay_residual.py --inventory
python3 -B residual/replay_residual.py
```
