# Which hypotheses select the kernel?

For a fixed comparison table $Q$ and unit row $e$ satisfying the tests below, the [selection theorem](RHCancelSelection.lean#L75) identifies both graphs by a single equation. It also gives the converse. If two tables agree with the equation at every entry, they solve the formal problem on that relation and unit.

## Two starting statements

**Point recognition.** With [the definitions of (4) and (5)](Directions.lean#L11), the statement about the whole row is

$$
\boxed{\displaystyle
\forall x,k,\quad x\sim k \iff x\in A_k \ \land\ x\equiv_k k.
}
$$

The left side means agreement at every test. The right side uses only the direction of $k$. The forward implication follows from the definitions. The reverse implication is a restriction on $Q$. In the presence of a blank it is [equivalent to the point fixed condition](RHStepPoint.lean#L53).

**The earlier formal datum.** [The theorem starting from the historical Lean definition](RHCancelDatum.lean#L68) has a single premise, `Concise.ContactInput.datum Q`. That premise includes geometric conditions. Using the earlier solution criterion `hs_exact_criterion` in the pinned `Selection.lean`, the theorem proves point recognition and finds a unit at which (5) computes the two solution tables. Every other solution at the same unit agrees entry by entry. Across different units, equality of both tables is equivalent to equality of the unit rows. This is uniqueness relative to a unit. It does not establish that all admissible unit rows coincide.

The [four-coordinate example](RHCancelBoundary.lean#L38) satisfies point recognition, symmetry, a blank, a unit, and a four-cycle. [No choice of unit](RHCancelBoundary.lean#L28) gives a solution in either placement. This disproves the implication from point recognition to existence of a solution of the formal kernel problem. The example has scalar cubic formulas of its own. What fails is the full return test for the pair.

## The actual equation

The [formula for both faces](RHCancelSelection.lean#L33) uses the normalized contact presentation $Q(e,e)$. If given the other face, the [canonical reconstruction](RHCancelDatum.lean#L41) first recovers both graphs via (5) and uses the contact relation of the partner for the formula. Write $z$ for a raw reading of $(y,x)$ in that presentation. Define the action

$$
S(z,b,a)\quad\Longleftrightarrow\quad a=b(1+z)^3.
$$

In Lean this is a sequence of relational operations. Add $z$ to the unit to obtain $c$, multiply $c$ by itself, multiply by $c$ again and act on $b$. For nonblank scalars multiplication is witnessed by a paired change. The zero case uses the blank rows. No basis vector, coordinate field, choice of a blank name or global assignment of representatives occurs in the resulting expression.

| Face | Test for the entry |
| --- | --- |
| Compact, value $a$ | $S(z,1,a)$ |
| Partner, value $b$ | $S(-z,b,1)$, with the blank value at the pole $z=1$ |

The [joint proof](RHCancelCriterion.lean#L81) supplies a four-cycle, skew-adjoint and self-adjoint identities, and the determinant and diagonal weight calculation on the same frame. At the compact unit the only power satisfying that weight test represents $1+1+1$. The determinant uses the recovered plane. The proof constrains powers and solution graphs within this formal problem. It gives no classification of arbitrary functions satisfying the boxed row test.

## Exactly what remains beside the boxed law?

The [necessary and sufficient conditions](RHCancelCriterion.lean#L25) for a normalized solution are the boxed law together with the following tests. All tests refer to the same $Q$.

1. $Q$ is symmetric and $Q(e,e)$.
2. $A_e$ consists exactly of blanks and points reached from $e$ by applying the first part of one [paired change](RHRepeatReading.lean#L15) twice.
3. For some $f$ with $Q(f,f)$, the [unit step](RHLocalUnit.lean#L53) $U$ and [perpendicular test](RHBlankTest.lean#L23) $W$ pass the following checks.

| Test | Inputs and required answers |
| --- | --- |
| Availability | Every input has a $U$ output and a $W$ output. |
| Forward agreement | If $Q(k,e)$, $a\in A_e$, $x\equiv_k a$, $U(x,u)$ and $U(a,v)$, then $u\equiv_k v$. |
| Blank answer | If $x\in A_f$, $W(x,u)$ and the row of $u$ is blank, then the row of $x$ is blank. |

These are conditions on the relation. They are displayed separately from the boxed law. The [split example](RHCancelBoundary.lean#L79) passes these tests while failing the boxed law. The four-coordinate example shows the converse failure. Neither statement establishes minimality of the individual tests.

The [specific failed comparison](RHCancelBoundary.lean#L63) is helpful. Take $e=(1,0,0,0)$, $f=(0,1,0,0)$ and $z=(1,0,1,0)$. The [unit diagram](RHLocalAnchor.lean#L23) allows both $e$ and $z$ as outputs of the blank. Test them at $k=z$, which contacts $e$. The inputs were identical, but the outputs disagree, since the underlying pairings of $e$ and $z$ with $z$ are $1$ and $2$. [The proof for all marks](RHCancelClosure.lean#L23) uses the stronger fact that no two live directions separate all four coordinates.

## How the argument closes the cancellation step

The [previous test](STEP.md) made sharing a unit-step output equivalent to equality of the two input rows. This shared-output test is now a conclusion.

1. [The two tests produce a blank](RHCancelAccess.lean#L24). At a unit contact, the point rule forbids a blank self-reading. With the other conditions this [diagonal test](RHCancelCriterion.lean#L65) is equivalent to point recognition. The [two marks are perpendicular](RHCancelMarks.lean#L111).
2. [Construct a predecessor of the blank](RHCancelOutput.lean#L70). An output silent on both axes would also be allowed at this predecessor. Forward agreement makes [every such output blank](RHCancelOutput.lean#L102).
3. [Classify points silent at the unit](RHCancelTransverse.lean#L66) and [prove that the two readings separate rows](RHCancelRank.lean#L84). The [plane theorem](RHCancelPlane.lean#L37) also recovers both coefficients, proves each live direction alone misses a point and obtains the inverse on rows.
4. [Conjugate the step](RHCancelInverse.lean#L104) so that its composite fixes the blank. It then fixes every row. This gives cancellation and [recovers agreement in both directions](RHCancelReturn.lean#L45). The resulting motion [reflects blank answers globally](RHCancelColumn.lean#L55).

Thus the conjunction selects the plane before the determinant is evaluated. The example with four coordinates already has the quarter-turn identities. Those identities alone cannot replace the forward agreement check.

## Verification

The [closed example](RHCancelClosure.lean#L60) constructs an instance and records the tests and selected graphs. [Recording](RHCancelClosure.lean#L35) uses proofs of the propositions. It introduces no rule for concluding that arbitrary inputs are admissible.

The 14 new modules contain 60 theorems and no new definitions. [Kernel replay](verification/cancel/totals.json) checked 7,275 declarations from an empty environment, including 5,594 theorem statements. Both corrupted proofs were rejected. The audited terms use no Lean axioms or Mathlib. [The inventory](verification/cancel/inventory.tsv) lists proposition inputs and local proof dependencies. The [driver](audit/check_cancel.py) checks the distinction between the local argument and the historical predicate, including that the early separation and inverse steps use no shared-output theorem.

To check the saved inventory, then run a fresh single-worker replay with the memory guard, use

```sh
python3 -B audit/check_cancel.py --inventory
python3 -B audit/check_cancel.py
```
