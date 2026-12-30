# Self-adjointness holds before testing a zero

The [general theorem](RHJoinedReturn.lean#L37) starts from the same input as [selection](../polarization/RHPolarSelection.lean#L46). There is a positive entry, projection reproduces each entry, and a single comparison table must return all readings along the given unit direction. Both faces, their duality and the identities below are conclusions. Starting again with either face [recovers the same comparisons](RHJoinedReturn.lean#L20).

## Reversing a pair

Write $p=\langle x,y\rangle$ and let $a^*$ denote the recovered adjoint. Read both faces of one object at the same pair. Use the recovered reciprocal with $0^{-1}=0$ throughout, including at a pole. Define

$$
C(x,y)=K(x,y)+L(x,y)^{-1}=(1+p)^3+(1-p)^3=2+6p^2 .
$$

The [adjoint proof](RHJoinedAdjoint.lean) works for **all points**. Reversing a pair conjugates its pairing. Translation by the unit, cubing, the reciprocal and addition commute with that conjugation. Hence

$$
K(y,x)=K(x,y)^*,\qquad L(y,x)=L(x,y)^*,\qquad C(y,x)=C(x,y)^* .
$$

Every diagonal entry is self-adjoint. An off-diagonal entry can be complex. In ordinary coordinates $C(1,1+i)=2-12i$ and $C(1+i,1)=2+12i$. Both readings satisfy the same law. The [older test](../joint-reflection/README.md) asked when a particular off-diagonal entry itself is real. That is a stronger requirement on that entry.

## A comparison that is always real

For scalars $x,y$, the [squared pairing](RHJoinedSquare.lean) is $\langle x^2,y^2\rangle$. With $N(a)=aa^*$, the [four readings](RHJoinedDistance.lean) give

$$
\Delta(x,y)=C(x,x)+C(y,y)-C(x,y)-C(y,x)=6N(x^2-y^2).
$$

This quantity is self-adjoint and nonnegative. In general $x$ and $-x$ give the same square. The unit resolves this ambiguity for the reflected pair.

Take any scalar $s$ and compare it with $y=1-s^*$. This is a test of the selected tables. It adds no condition to selection. The [two parts](RHJoinedReflection.lean) are

$$
H=s-y=s+s^*-1,\qquad J=s-s^*,\qquad s+y=1+J.
$$

Multiplication by $H$ is self-adjoint and multiplication by $J$ is skew-adjoint on the same plane. The [scalar proof](RHJoinedScalar.lean) uses both identities. Since $s^2-y^2=H(1+J)$ and $N(1+J)=1+N(J)>0$,

$$
\boxed{\Delta(s,1-s^*)=6N(H)(1+N(J)).}
$$

If $s=\sigma+it$ in ordinary complex coordinates, this is $6(2\sigma-1)^2(1+4t^2)$. The skew term can never cancel the unit, even when $J=0$. The [row proof](RHJoinedRows.lean) gives

$$
C(s,\cdot)=C(1-s^*,\cdot)
\quad\Longleftrightarrow\quad \Delta(s,1-s^*)=0
\quad\Longleftrightarrow\quad s+s^*=1.
$$

Row agreement implies equality of the two sums by testing the two columns $s,y$. Conversely, vanishing forces $H=0$, so the inputs agree as comparison rows and every column agrees. Lean expresses equality of the two rows as agreement on every probe and every possible output. There is no requirement that two names for the same row be identical.

**Scope for RH.** These formulas have no strip, radius or zero hypothesis. A proof for classical RH would still have to link each nontrivial zeta zero to vanishing of this particular comparison. In complex coordinates that implication is equivalent to RH. Even equality of two individual zeta values would need a reason to give equality of entire kernel rows. No such identification is used here. The [earlier exceptional pair](../joint-reflection/EXCEPTION.md) concerns equality of readings in a single comparison.

## What the replay establishes

The [solution theorem](RHJoinedSolution.lean) packages the identities. The [closed example](RHJoinedReturn.lean#L63) also records the independent [cut results](../zeta-cuts/README.md) and [the recording rule](RHJoinedRecord.lean) on that solution. The reader specializes a universal record to a previously constructed example. The [audit driver](Readback.lean.inc) recovers both the reader and writer from their own records, then reads, rewrites and reads each theorem with the recovered rules. The original proofs are checked first. This operation preserves hypotheses and does not turn an implication into a proof of its antecedent.

The [empty-kernel replay](../verification/adjoint-kernel/replay.txt) checked 17,472 declarations and 13,984 complete theorem statements. It rejected a corrupted proof, interchanged rule records and a changed readback type. All 67 new source declarations reported empty axiom lists. The proof dependencies contain no Mathlib or declared axioms. The checker, its type theory and the software running it remain trusted.

The [inventory](../verification/adjoint-kernel/theorems.tsv.gz) has 221 statements with no outer arguments, 1,260 with parameters only and 12,503 with proposition arguments. See the [new hypotheses](../verification/adjoint-kernel/hypotheses.tsv), [proof references](../verification/adjoint-kernel/routes.tsv) and [counts by theorem](../verification/adjoint-kernel/scope.tsv). The general theorem uses 2,750 theorem statements. The cut results enter the closed example separately.

Run the following from the RH directory to inspect the saved evidence and test exact coordinates.

~~~sh
python3 -B adjoint-kernel/replay_joined.py --inventory
python3 -B adjoint-kernel/routes_joined.py --inventory
python3 -B adjoint-kernel/check_coverage.py
python3 -B adjoint-kernel/test_joined.py
~~~

The [coverage check](check_coverage.py) compares named Lean declarations with the ledger and, when present, the sibling modular ledger with the same entries. It does not check proof bodies. The saved run reused matching compiled modules and replayed the kernel driver in full. For a new replay, prepare the [base](../polarization/README.md) and run `python3 -B adjoint-kernel/replay_joined.py` with one guarded worker at 9,536 MiB.
