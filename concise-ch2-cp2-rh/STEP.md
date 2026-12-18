# Which comparisons select the cubic?

The original question concerns the whole state. The relationships of $\Sigma$ determine a comparison rule $\mathcal K(\Sigma)$. Evaluating by that rule must produce a state $\Sigma'$ whose relationships determine exactly the same rule, including its unit. The state may change.

The [joint theorem](RHStepJoint.lean#L24) makes a conditional selection precise. For one relation and one unit, the same construction gives a four-cycle, both adjoints, the metric determinants, normalized diagonal weights and the two tables of the cubic. The proof has two inputs. One concerns point recognition by (4) and (5). The other concerns which comparisons the evaluation makes. Both are spelled out below.

## A fixed point using only (4) and (5)

Write $P(Q)$ for the following [operation on relations](RHStepPoint.lean#L11).

$$
P(Q)(x,k)\quad\Longleftrightarrow\quad x\in A_k(Q)\ \land\ x\equiv_k^Q k.
$$

Here $A_k$ consists of the rows equal to $k$ and the rows sharing no contact with $k$. Agreement in direction $k$ means agreement at every member of $A_k$. [Equations (4) and (5)](Directions.lean#L11) are the only ingredients.

* For every $Q$, [the second application](RHStepPoint.lean#L28) gives equality of rows of $P(Q)$. Consequently [the third gives the same result as the second](RHStepPoint.lean#L46).
* If $Q$ has a blank row, [the following equivalence](RHStepPoint.lean#L53) holds without symmetry or any geometry.

$$
\boxed{P(P(Q))=P(Q)\quad\Longleftrightarrow\quad
  \forall x,k,\ P(Q)(x,k)\ \longleftrightarrow\ x\sim_Q k.}
$$

All relation equalities here mean equivalence at every argument. A blank row has no contacts. A [four-point table](RHStepExample.lean#L11) shows why the qualification matters. Two leaves touch different hubs. Both hubs touch each other and themselves. The point rule is fixed and identifies the two leaves, even though the original rows differ. The geometric construction below supplies a blank.

This point operation is a proposal for reading one aspect of the state. A fixed point of this operation alone has no scalar unit, metric or measure attached to it.

## Which geometric conditions remain?

Let $D(k,a)$ mean that $a$ has no contact in $A_k$. A [paired change](RHRepeatReading.lean#L15) acts in the two slots of a comparison. Let $S$ denote the [unit step](RHLocalUnit.lean#L53) constructed from the [contact diagram](RHLocalAnchor.lean#L23), and $W$ the [perpendicular test](RHBlankTest.lean#L23). Both are computed from $Q,e,f$. The [geometric conditions](RHStepCommon.lean#L23) are the following.

1. $Q$ is symmetric and $Q(e,e)$ holds.
2. $A_e$ consists exactly of blanks and endpoints obtained by applying the same first member of a paired change twice to $e$.
3. There is an $f$ with $Q(f,f)$ for which all three tests below hold together.

| Test | Required property |
| --- | --- |
| Shared outputs of $S$ | $x\sim_Q y$ exactly when some $u$ satisfies $S(x,u)$ and $S(y,u)$. |
| Comparisons after $S$ | For $Q(k,e)$ and $D(f,a)$, if $x\equiv_k a$, then any outputs of $x,a$ agree at $k$. |
| Answers to $W$ | Every input has an answer. A blank answer requires a blank input. |

The [alternative formulation](RHStepReturn.lean#L93) replaces row equality in the first test with $P(Q)(x,y)$. Symmetry of sharing an output then [supplies point recognition](RHStepReturn.lean#L82), so a separate point condition is unnecessary in that formulation.

**What was removed.** The previous unit test required a two-way comparison in every direction. [Perpendicularity of the marks](RHStepCross.lean#L83) now follows before that two-way law. For any direction contacting the unit, each input has [a representative silent at the other mark](RHStepProxy.lean#L69). Comparing their outputs identifies whole rows on that axis. Shared-output cancellation then [recovers the reverse implication](RHStepReflect.lean#L23). Paired changes extend this to [every direction](RHStepReturn.lean#L21) for the original marks.

## Where the conditions meet

With those geometric conditions held fixed, [three statements are equivalent](RHStepCommon.lean#L101).

1. $P(P(Q))=P(Q)$.
2. For every $x$ contacting $e$, the raw diagonal reading of $(x,x)$ cannot be blank.
3. There is a paired motion $J$ acting in both slots with a genuine four-cycle through $e$.

The [operator proof](RHStepCommon.lean#L77) constructs this cycle before a solution or chart is supplied. For the raw comparison $B$ the same $J$ satisfies

$$
J^2=-I,\qquad B(Jx,y)+B(x,Jy)=0,\qquad
B(J^2x,y)=B(x,J^2y).
$$

Thus $J$ is skew-adjoint and $J^2$ is self-adjoint. The proof uses the cycle to recover a frame. Since both adjoint identities follow for that cycle, counting them as two independent dimension tests would overstate their role.

Write $a$ for a kernel diagonal, $m$ for the determinant of the normalized chart metric and $\mu$ for the relative weight satisfying $a\mu=m$. The [density calculation](RHStepDensity.lean#L24) identifies $m$ with the determinant of the first response, and proves the following values uniquely up to equality of rows.

| Face | Diagonal law | Relative weight |
| --- | --- | --- |
| Compact | $a m=1$ | $\mu=m^2$ |
| Partner inside the ball | $a=m$ | $\mu=1$ |

The relative weight is the algebraic factor obtained by dividing metric density by the diagonal. The calculation leaves the integration functional, its normalization constant and an integral reproduction identity open.

At the compact unit the base is $1+1$. [The internal calculation](RHStepPower.lean#L24) asks which power $a_k$ of that base satisfies $a_k\mu=m$. It proves $k\sim 1+1+1$, and for $k=n+1$ it proves $n\sim 1+1$. The argument uses the recovered arithmetic and works with several names for a value. The metric determinant here already uses the recovered two directions.

There is a separate [arbitrary dimension calculation](RHStepVolume.lean#L54). In the constructed field, the full $n$-column response has determinant $V_n$ computed by minors. At the unit, one density $m$ can satisfy both $a m=1$ for the cubic diagonal and $V_n m=1$ exactly when $n=2$. No candidate list enters. The [four-coordinate example](RHLocalFourWitness.lean#L37) satisfies the cycle and both adjoint identities. Its compact diagonal is $8$ and its full determinant is $32$. This example fails the simultaneous test. It does not refute full DRK reproduction.

The [selection statement](RHStepJoint.lean#L91) identifies both tables entry by entry at the given relation and unit. They use $a=b(1+z)^3$ in opposite slots, with the sign reversed on the reciprocal side and a zero convention at its pole. A [closed example](RHStepClosure.lean#L125) realizes the joint conclusion without a supplied relation, field or proposition.

## What still needs a proof

The missing implication concerns the whole state. Does its exact reproduction force the geometric tests above, or supply another way of proving that the response accounts for every measured direction? The comparison between arbitrary dimension and the recovered plane requires that identification. No uniqueness of all possible states or identification with an external complex field follows. The [solution record](RHStepClosure.lean#L25) stores the reduced tests and consequences. Recording a proposition uses a proof of it.

## Verification

The new modules contain 62 theorems and two definitions. The audit replayed 7,228 declarations from an empty Lean environment and checked 5,559 theorem statements, including dependencies. Both corrupted proof controls were rejected. No Mathlib import or Lean axiom occurs in the audited proof dependencies. This is a result about the proof terms. The explicit conditions of the selection theorem remain in its type.

The [declaration inventory](verification/step/inventory.tsv) lists the proposition inputs of each theorem, including intermediate lemmas. The [audit](audit/check_step.py) checks the proof dependencies by group and verifies that the forward operator calculation uses no previously selected solution. The [replay totals](verification/step/totals.json) include the earlier dependencies. From this directory run the saved audit or the serial kernel replay respectively.

```sh
python3 -B audit/check_step.py --inventory
python3 -B audit/check_step.py
```
