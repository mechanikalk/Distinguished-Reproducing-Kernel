# When does a relation force a nontrivial return?

[Case split](ReturnRigidSplit.lean#L51) · [Exact growth](ReturnRigidGrowth.lean#L36) · [Recovery from the interior](ReturnRigidRebuild.lean#L83) · [All statements](rigid-inventory.md) · [Expanded inputs](rigid-inputs.md)

## A single absent comparison suffices

Let \(Q(x,y)\) express incidence. A row is the predicate \(Q(x,\cdot)\). Different names may have the same row. Assume the four simultaneous [local tests](rigid-inputs.md#rb_constraints) for two reference names \(e,o\). Lean proves an exhaustive [alternative](ReturnRigidSplit.lean#L51).

| Reference names | Incidence | Paired motions |
|---|---|---|
| \(e=o\) | Every pair is incident. | Every row is stationary. |
| \(e\ne o\) | No point is incident with itself. The only isolated point is \(o\). | Exactly one point has a stationary row, namely \(o\). |

Either **one missing comparison anywhere** or **distinct reference names** suffices to obtain the second case. The [equivalent criteria](ReturnRigidSplit.lean#L68) include a missing self-edge at any one point. There is no initial decision procedure for equality, incidence or existence of a loop. The [diagonal walk test](ReturnRigidSplit.lean#L42) decides equality of these two names constructively.

The [unmarked input](ReturnRigidSplit.lean#L37) is now

\[
\neg\bigl(\forall x,y,\ Q(x,y)\bigr)\quad\land\quad
\exists e,o,\ \mathrm{rb\_constraints}(Q,e,o).
\]

The negation does not supply an absent pair. A witness follows from the constraints. The four tests are symmetry of incidence, a parallel shift, simultaneous local walks on the reference axis and incidence-preserving turns with a radial address. A radial point relative to \(x\) is \(x\) itself or a point sharing no neighbor with \(x\). The [full expansion](rigid-inputs.md) contains 15 project definitions and one structure with its constructor. The count is unchanged. The earlier radial noncoverage test has been eliminated. The equivalence to the earlier input is proved in [both directions](ReturnRigidSplit.lean#L85).

## Why a stationary reference is impossible

Suppose the names are distinct and the reference row stays fixed under every first component of a paired motion. If \(e\) lacks a loop, the previous stationary-point argument already forces \(e=o\). Suppose \(e\) has a loop. The [axis](ReturnRigidAxis.lean#L36) then reduces to \(e,o\), whose neighborhoods are disjoint.

A point is quiet relative to an axis if it contacts no point on that axis. The [last step of a returning walk](ReturnRigidLast.lean#L36) can start at a point with a loop. All its quiet successors are among \(e,o\). Two arguments finish the proof.

* **With a loop at both marks**, a quiet region [cannot contain both](ReturnRigidInterchange.lean#L58). Turning its base to \(e\) and a quiet image to \(o\) would violate the preimage address of the second turn. The last step and transitivity now imply that every angular layer has at most one distinct row. An exchange of the marks preserves the layers. The terminal layer would have to contain both different rows. See [the contradiction](ReturnRigidUniform.lean#L72).
* **With no loop at \(o\)**, the quiet region at \(e\) has two rows, one at \(o\) and one at a loop \(f\). The [shift](ReturnRigidShift.lean#L36) bounds the number of rows meeting \(e\) by two. Its image \(t\) of \(f\) meets both \(e\) and \(f\). A loop at \(t\) would have three different neighboring rows. Turning \(t\) to \(o\) then produces a loop disjoint from \(t\), and hence disjoint from \(e\). Only \(o\) could be that point. See [the contradiction](ReturnRigidMixed.lean#L37).

The [combined argument](ReturnRigidOrigin.lean#L37) passes the impossibility of the first case directly to the second. It requires no excluded middle. The [isolated point](ReturnRigidOrigin.lean#L46) follows before arithmetic, temperature or either chart has been reconstructed. It is [independent of the choice of reference names](ReturnRigidRebuild.lean#L40).

## Exact preservation and new observations

Let \(K\) be the recovered compact comparison table. Begin at \(x_0=o\) and take \(x_{n+1}\) to be the label on the diagonal at \(x_n\). Lean uses the [graph of this recurrence](ReturnRigidTrace.lean#L36) and proves that every step has a unique value, avoiding a choice function. The index \(n\) is an external Lean natural number used to state the theorem.

Stage zero consists of the isolated point. Each step keeps the old names and adds every comparison label of two old names. [The iterate bounds its whole stage](ReturnRigidTrace.lean#L73) in the radial preorder, and the next iterate lies outside even its radial closure. At each step there exists a probe \(t\) with

\[
Q(x_{n+1},t),\qquad
\forall a\text{ in stage }n,\ \neg Q(a,t),\qquad
Q(x_m,t)\ \Longleftrightarrow\ m=n+1 .
\]

The probe can be external to the observed stage. [The proof](ReturnRigidGrowth.lean#L36) preserves every previous table entry and exhibits a new entry at the previous diagonal maximum. The [matching theorem](ReturnRigidGrowth.lean#L81) gives an infinite identity matrix of incidences as nonempty families of rows and probe sets. It requires no simultaneous selection of representatives. The [same index and every observed entry](ReturnRigidRebuild.lean#L83) survive decoding the compact table from the hyperbolic interior.

Within the four tests, existence of a growing sequence of observed rows with a genuinely new incidence at each step is [equivalent to nonuniversality](ReturnRigidRebuild.lean#L53). This condition concerns distinguishable relationships. Adding arbitrarily many duplicate names to a full relation cannot satisfy it.

## The two generators and the limits of selection

[The operator theorem](ReturnRigidEntry.lean#L36) starts with the four tests and one missing comparison. In every nonzero direction it proves the following signs on the same recovered chart.

| Generator | Positive form | Indefinite form |
|---|---|---|
| Hyperbolic boost | self-adjoint | skew-adjoint |
| Compact rotation | skew-adjoint | self-adjoint |

The same theorem proves the simultaneous product laws, a nontrivial involution, a response with exponents \(3,2\), and a nonzero direction on which the generators differ. The [closed example](ReturnRigidEntry.lean#L74) has repeated names and two phase orientations. The [recording result](ReturnRigidEntry.lean#L59) includes the input, its recovery equivalence, the strict extension criterion and the recording rule at every finite depth. The rule records a proposition given its proof.

This establishes unique isolation inside a solution. Uniqueness of the entire mathematical structure up to isomorphism remains open. The four incidence conditions still have to be justified from the intended reproduction principle if that principle alone is to be the starting point. The work does not select the complete classical complex spaces or derive an independent temperature scale.

## Verification

* The [inventory](rigid-inventory.md) lists 58 theorems and two definitions in 16 modules. All 60 axiom lists are empty. Only the closed example uses the constructed model. The other results collectively reach 5,155 declarations, including 3,916 proofs.
* The [dependency report](rigid-audit.json) records 129 declarations including 68 proofs for nonstationarity of the reference. The combined check of isolation, uniqueness of the stationary point and the decision between the two cases reaches 162 declarations including 94 proofs. Both scopes use the elementary lemma `dc_parallel_row` about parallel relations. They do not reach scalar or chart reconstruction, the temperature response or either operator.
* Two independent runs produced identical [input](rigid-input.txt), [log](rigid-replay.log) and [audit](rigid-audit.json). Each fresh kernel checked 14,901 submitted declarations including 11,033 proofs plus 250 generated recursors, for 15,151 declarations in total. Both rejected a corrupted proof and checked the recording of the submitted proofs. The kernel starts with zero imports at trust level zero. The main closure has no Mathlib, Drk, opaque definitions, quotient primitives, placeholders or named Lean axioms. Verification presupposes Lean's type theory and kernel.
* In a [separate historical comparison](legacy/README.md), three unproved equalities of propositions imply ten other pending statements. This proof uses selected historical libraries and primitive quotients. It makes no change to the [historical counts](rigid-history.json) of 4,908 retained or recovered original statements and 2,435 remaining, including helpers.

## Rechecking

The saved evidence can be checked with Python alone.

```sh
python3 -B check_rigid.py
```

A fresh replay uses Lean 4.29.1 and compiled parent modules on the paths in [lean.sh](lean.sh) and [lean_path.txt](lean_path.txt). The historical comparison also needs the compiled historical libraries. The archive contains the sources, parent archive and saved evidence. Compiled modules are external.

```sh
ulimit -s 65520
python3 -B replay_rigid.py
python3 -B legacy/replay_legacy.py
```
