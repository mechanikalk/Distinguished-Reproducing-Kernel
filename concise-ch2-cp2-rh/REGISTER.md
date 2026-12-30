# One kernel equation and its inverse

The starting relation is the original `Concise.ContactInput.datum Q` in the bundled base. [Selection](RHShearSelection.lean#L52) and the [observation test](RHShearClosure.lean#L25) fix the two tables entry by entry at each admissible unit. [Their unit and degree constraints](RHShearUnits.lean#L25) hold on the same relation. See the [derivation](SHEAR.md) for the joint argument from the local comparison to two directions, the four-cycle and the determinant.

## Recovering either face from the other

Let $e$ be an admissible unit and $o$ the recovered blank. With $x,y$ in the common ball, take an opposite $n$ of $x$. Write $c$ for an output of the compact table at $(n,y)$ and $a$ for an output of its partner at $(x,y)$. With multiplication read on the recovered axis, the new [inverse theorem](RHRegisterInverse.lean#L55) gives

$$
ca=ac=e,\qquad cp=z\ \Longleftrightarrow\ az=p.
$$

The second equivalence holds for every input and output, including the blank. In scalar notation, $a_{\rm out}=(1+r)^3 b_{\rm in}$ is the common action. Reflecting the first point changes $r$ to $-r$. On the common ball the reflected coefficient $(1-r)^3$ and the partner undo each other.

There are two separate converses. Given the [compact output](RHRegisterInverse.lean#L25), the product test characterizes every partner output. Given the [partner output](RHRegisterInverse.lean#L41), it characterizes every compact output at the reflected point. The [existence proof](RHRegisterInverse.lean#L75) supplies a nonblank point in the ball, the blank itself and all required cell witnesses. At a pole outside the stated domain the partner reports the blank. It would be incorrect to use the product test there.

The [entry theorem](RHRegisterInverse.lean#L105) has only the original datum as a proposition input. It proves an admissible unit exists and that every such unit admits a pair of tables. Every pair passing the original observation test records this inverse law. No external field or classification of geometries enters the theorem.

## What is recovered in one solution

The [joint proof](RHRegisterReturn.lean#L47) is stated first for a proposition $Z$ and a family of conclusions $B$ on a recovered frame. The [driver](audit/Everywhere.lean.inc) instantiates these with the actual conjunction of all 11,440 checked theorem statements and the actual applications of those theorems. It supplies both the proof of $Z$ and the rule for deriving the applications from that single conjunction. The resulting checked statement, `ModularAudit.AllInputs`, quantifies over just a carrier and a binary relation before the equivalence.

* From the datum, pass to the occupied rows carrying the two tables. After a reply, every finite history has a record of the continuing solution, the conjunction, and its rule for obtaining the applications. The applications at both the initial and final tables are recorded.
* The [reverse direction](RHRegisterReturn.lean#L25) reads a record along such a history and uses the row correspondence and its axis condition to recover the original datum. The reader takes neither the original datum nor a separate proof of the conjunction as an input.

The [second presentation](RHRegisterContact.lean#L24) uses the same tables and the contact relation recovered from the partner. The proof derives a single origin, incoming mark, perpendicular motion and additive slide together. It supplies the whole reading, direction and shear tests on that presentation. The [application code](audit/Witnesses.lean.inc) also retains the actual witnesses in 76 conclusions that depend on a proof argument.

In particular, the audit checks complete applications of the [separation theorem](RHShearRank.lean#L73), [four-cycle](RHShearCycle.lean#L42), [adjoint laws](RHShearCycle.lean#L61), [cubic action](RHShearCubic.lean#L48) and [both table formulas](RHShearTables.lean#L60). The sole proposition argument of the selection, observation, unit and inverse results is supplied on the original frame. The proof of selection itself precedes this audit. The audit reuses that proof when applying it on a solution.

## Reading the inventory

| Item | Count |
| --- | ---: |
| Complete theorem statements | 11,440 |
| Applications on the original frame | 7,008 |
| Additional applications on the contact presentation | 1,128 |
| Distinct theorems with an application on at least one presentation | 7,170 |
| Outer proof argument occurrences | 38,051 |
| Supplied on at least one presentation | 13,146 |
| Unmatched on either presentation | 24,905 |

The two applications can refer to the same theorem. The last two counts divide the proof arguments by position. They do not combine proofs from incompatible applications. The original frame supplies all 87 occurrences of the datum. The contact presentation supplies all 120 whole readings and all 15 direction tests. It also supplies 285 of 290 reproduction arguments and 296 of 305 perpendicular motions. The unmatched positions remain explicitly conditional in this inventory.

The [occurrence table](verification/register/occurrences.tsv) lists each outer proof argument once, with separate columns for the two applications. The [original frame](verification/register/frame.tsv) and [contact frame](verification/register/contact-slots.tsv) give the slot names. The [predicate summary](verification/register/heads.tsv) groups them by the head of the type. The [original](verification/register/applications.tsv) and [contact](verification/register/contact.tsv) tables identify the data and hypotheses left in each application. Binder positions start at 1 and slot numbers at 0. A dash means there was no match in that application.

These are occurrences of arguments, including local variables in general lemmas. No count of occurrences is a count of axioms. The full conjunction keeps the quantifiers and hypotheses of every theorem. A proof of an implication does not supply the antecedent. Likewise, recording a proposition uses a proof. The [projection paths](verification/register/projections.tsv) show which parts of the conjunction supplied the applications.

The [manuscript index](verification/register/claims.tsv) lists internal comparisons for 140 of 198 named assertions. The [three comparisons in this step](scope/register.tsv) include a first match for the unnumbered inverse statement, item 309. The 58 unmapped named assertions are a separate question about coverage of the manuscript.

## Rechecking

The [audit](audit/check_register.py) includes all 837 top-level Lean files, the [supplier proofs](audit/DatumSuppliers.lean) and the original modular endpoints. It compares the proof dependencies and argument lists against 22 earlier inventories, including overlapping files. In the [combined inventory](verification/register/inventory.tsv) the additional 16 theorems comprise eight supplier results and eight results from the three new files.

The [joint replay](verification/register/totals.json) checked 14,432 declarations in an initially empty Lean kernel at trust level zero. Lean generated another 89 recursors. The proof dependencies contain no axioms, holes, Mathlib declarations or imported external geometric classification. The audit code that builds the terms uses Lean's metaprogramming environment. The kernel checks the resulting proof terms independently. This claim concerns the checked terms and presupposes Lean's logic and kernel.

Run the following commands in the extracted folder. The first two read the evidence without running Lean. The last rebuilds as needed and compares a fresh serial replay with the saved evidence under a 9,536 MiB guard.

```sh
python3 -B audit/check_register.py --inventory
python3 -B audit/test_register.py
python3 -B audit/check_register.py
```
