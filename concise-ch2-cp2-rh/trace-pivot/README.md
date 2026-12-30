# Inverting the trace-shifted quadratic

[Lean proves manuscript assertion 305 on the recovered scalar axis](RHTracePivot.lean#L595) and constructs the [inverse explicitly](RHTracePivot.lean#L579). The [source index](../scope/claims.tsv#L199) locates the statement at lines 1400–1403 of the fixed-point manuscript.

The following paper argument works over any characteristic-zero field. Let $A$ be a square matrix of any finite size. Write $t=\operatorname{tr}A$ and assume

$$
(A+tI)^2=\kappa I,\qquad \kappa\ne0.
$$

Then $\kappa-t^2\ne0$ and

$$
A^{-1}=\frac{A+2tI}{\kappa-t^2}.
$$

## A trace calculation by removing one label

Suppose $A^2=dA$ with $d\ne0$. We prove that $\operatorname{tr} A=md$ for an integer $m$ between zero and the matrix size. Induct on the size, with $m=0$ for the empty matrix.

If the last row vanishes, remove its row and column. Every retained entry of $A^2$ has zero contribution through the deleted label, so the smaller square still satisfies the identity. Its trace is unchanged.

Otherwise choose any nonzero entry $h=A_{nj}$ of the last row. Let $c$ denote column $j$ and $r$ the last row. Even when $A_{nn}=0$, the equations

$$
 Ac=dc,\qquad rA=dr,\qquad rc=dh
$$

follow by reading the corresponding column, row and entry of $A^2=dA$. Set $B=hA-cr$. The last row of $B$ vanishes, and direct multiplication gives

$$
 B^2=h^2dA-hdcr-hdcr+dhcr=hdB.
$$

Summing diagonal entries gives $\operatorname{tr} B=h\operatorname{tr} A-rc=h(\operatorname{tr} A-d)$. Remove the last label of $B$ as above. Since $hd\ne0$, induction on the smaller matrix gives $\operatorname{tr} B=m'hd$. Cancelling $h$ yields $\operatorname{tr} A=(m'+1)d$ as required. The resulting count is independent of the pivot since $d\ne0$ and the field has characteristic zero.

## The inverse

If $\kappa=t^2$, then $t\ne0$ and $-2t\ne0$. Expanding gives $A^2=-2tA$. The calculation above gives $t=-2mt$ and hence $(1+2m)t=0$, impossible in characteristic zero. Now

$$
 A(A+2tI)=(A+2tI)A=(\kappa-t^2)I
$$

proves both inverse laws. Neither a decomposition into eigenspaces nor trace balance enters the argument.

## What the Lean proof uses

[Scalar](RHTracePivot.lean#L18) groups possible names of an entry on the recovered axis. It requires an inhabited predicate of aligned names that all have the same row. A [single aligned point](RHTracePivot.lean#L38) can always serve as an entry. Equality compares rows. The proof forms sums, differences and products of predicates directly. No representative has to be chosen simultaneously for all entries. [Matrix multiplication](RHTracePivot.lean#L288) has exactly the entry predicates of the existing `IndexProduct`.

The [trace theorem](RHTracePivot.lean#L384) proves existence of a count $m$ with $\operatorname{tr}A=dm$ even when $d=0$. Its statement omits the upper bound and uniqueness discussed in the paper argument. [The obstruction](RHTracePivot.lean#L405) uses nonvanishing of the recovered successor of $m+m$. [Expansion](RHTracePivot.lean#L534) starts with the square of the shifted matrix. [Nonvanishing of the denominator](RHTracePivot.lean#L548) and the [two products](RHTracePivot.lean#L579) then follow.

The [finite sum](../RHIndexSum.lean#L31) is given by insertion of fresh labels. [Coverage](RHTracePivot.lean#L445) is a proof for each label. [A duplicate-free list](RHTracePivot.lean#L625) and [every usual size](RHTracePivot.lean#L653) supply such enumerations. The main algebra proof uses neither natural numbers nor lists. They appear in the separate proofs about labels. [The identity matrix](RHTracePivot.lean#L679) supplies an example of the shifted equation with $\kappa\ne0$ at every size.

## Where the hypotheses enter

| Theorem | Input | Conclusion |
|---|---|---|
| [Nonsingularity](RHTracePivot.lean#L595) | A recovered axis, an enumeration, the shifted equation and $\kappa\ne0$ | A two-sided inverse |
| [Recovery from a solution](RHTracePivot.lean#L715) | A solution on the two graphs | An axis, the full matrix laws and their membership |
| [Selection](RHTracePivot.lean#L725) | One positive entry and [the current evaluation](../OPPOSED.md) | At every unit the two selected graphs record the evaluation and the matrix laws |
| [Closed example](RHTracePivot.lean#L751) | None | A nonempty instance with the matrix laws at every size |

The theorem covers the recovered scalars. No equivalence with an externally defined complex field is asserted. The shifted equation and $\kappa\ne0$ describe which matrices the lemma concerns. They remain inside the recorded implication. The construction adds no condition to the return equation.

## Checks

The [joint replay](../verification/trace-pivot/replay.txt) verified 16,426 declarations and 91 additional recursors in an initially empty kernel. It rejected a corrupted proof and checked 13,134 complete theorem recordings. The separate replay of the matrix lemma used 630 declarations including 487 theorems. The [inventory](../verification/trace-pivot/inventory.json) gives the statements, outer binders and direct local dependencies for the 81 new theorems, 20 definitions and one structure.

The [updated index](../verification/trace-pivot/claims.tsv) links 192 of 198 named assertions to internal work, including partial results. Six remain unmapped. The [new comparison](../verification/trace-pivot/comparisons.tsv) leaves the external source status unchanged.

Check the saved evidence from the package root without launching Lean.

~~~sh
python3 -B trace-pivot/replay_pivot.py --inventory verification/trace-pivot
python3 -B trace-pivot/check_evidence.py
python3 -B trace-pivot/test_evidence.py
python3 -B trace-pivot/check_pivot.py
~~~

For a fresh build and joint replay, run these commands in sequence. Each Lean job is guarded at 9,536 MiB and uses one worker.

~~~sh
python3 -B audit/check_axisread.py
python3 -B trace-pivot/replay_pivot.py
python3 -B trace-pivot/check_evidence.py --compare
~~~

The [finite check](check_pivot.py) tests all scaled idempotents of size two with entries from $-2$ to $2$ and $d$ in $\{-2,-1,1,2\}$, and the idempotents of size three with entries from $-1$ to $1$.

For each scaled idempotent $P$ the check also constructs $S=2P-dI$, $t=\operatorname{tr}(S)/(n+1)$ and $A=S-tI$. It verifies $\operatorname{tr}(A)=t$, $S^2=d^2I$ and both inverse identities above with $\kappa=d^2$.
