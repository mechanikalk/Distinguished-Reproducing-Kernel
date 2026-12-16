# Two generators from a binary relation

[Operator theorem](ReturnBasisConsequences.lean#L50) · [Input](ReturnBasisCriterion.lean#L37) · [All input definitions](basis-inputs.md) · [All new propositions](basis-inventory.md) · [Kernel log](basis-replay.log)

## Where the two adjoint signs occur

The sign depends on which form is held fixed. Let \(P\) be the positive form and \(N\) the indefinite form on the same homogeneous coordinates. The [operator theorem](ReturnBasisConsequences.lean#L50) proves this table for every nonzero direction \(v\). It also exhibits a nonzero direction where the two actions have different outputs.

| Generator | Positive form \(P\) | Indefinite form \(N\) |
|---|---|---|
| Hyperbolic boost \(B_v\) | self-adjoint | skew-adjoint |
| Compact rotation \(C_v\) | skew-adjoint | self-adjoint |

In Lean, `s = true` selects the compact generator, `t = true` selects the positive form and `skew = true` tests the minus sign. The identity holds for **all** inputs precisely when `skew = cond s t (!t)`. For the zero generator both signs work.

The same chart admits one direction map \(D\) satisfying both ordered products

\[
C_{Dv} B_w = B_v C_{Dw}, \qquad C_{Dv} C_{Dw} = -B_v B_w .
\]

The joint laws rule out an involution fixing every scalar. The adjoint signs by themselves do not rule out real matrices. The same construction gives the response with exponents \(3,2\) at each point. These are algebraic results on the recovered chart. No classification of families, analytic completeness or cosmological interpretation is used.

## What is supplied

The input is a type of names and a binary incidence relation \(Q\). Two names can have the same row. The [expanded input](basis-inputs.md) has 15 project definitions, the structure `Parallel` with its constructor, and 13 core logical declarations. The preceding chart used 18 project definitions and that same structure. Counts measure the vocabulary reachable from the definition. They do not count independent axioms.

A point \(y\) is radial to \(x\) if \(y=x\) or the two points have no common neighbor. A loop means \(Q(y,y)\). The input [rules out coverage](ReturnBasisCriterion.lean#L37) of all radial sets by loops and asks for two names \(e,o\) satisfying [four simultaneous conditions](ReturnBasisConditions.lean#L40).

1. Incidence is symmetric.
2. A [parallel shift](ReturnBasisShift.lean#L36) takes some neighbor of \(e\) to \(o\) and \(o\) to \(e\). Each occupied row without contact on the radial set of \(e\) has one incident pair related by that shift.
3. For each pair of radial targets distinct from \(o\), a [local return](ReturnBasisWalk.lean#L46) advances two points by the same paired motion. Another paired motion closes the diagram. A layer of perpendicular directions returns to the first target with every endpoint radial to it. The length and both motions can vary with the targets.
4. Every point can be taken onto the axis up to row equality by an [incidence-preserving turn](ReturnBasisTurn.lean#L36). The turn completes a square with each paired motion. A preimage of \(e\) under this turn agrees on the axis with some radial point.

## Why the exceptional point is forced

A loop at \(e\) would [put a loop in every radial set](ReturnBasisDiagonal.lean#L37). Turn a point \(x\) onto the axis. If its image has the row of \(e\), the loop pulls back to \(x\). In the disjoint case its radial representative has no common neighbor with \(e\), and the preimage of \(e\) is radial to \(x\) and has a loop. Noncoverage therefore rules out a loop at \(e\). The [shift argument](ReturnBasisShiftOrigin.lean) now proves that \(o\) has no neighbors.

The noncoverage clause can also be stated in terms of symmetry. Call a row stationary when every first component of a paired motion leaves its incidence unchanged. Under the other tests [each of the following suffices and is necessary](ReturnBasisCriterion.lean#L64).

* It is impossible for every row to be stationary.
* There is a radial set containing no loop.
* The reference has no loop.
* The exceptional point is isolated.
* There is a paired motion sending \(e\) to a neighbor of \(e\) while \(e\) has no loop.

[The stationary point is unique](ReturnBasisFixed.lean#L83). The proof [from nonstationarity to isolation](ReturnBasisActive.lean#L64) uses only incidence and motions. Its separate dependency audit is described below. The converse also uses the reconstruction. [A full relation with coincident marks](ReturnBasisCriterion.lean#L109) passes all four conditions, yet every row is stationary. This example leaves open whether distinct marks alone or a missing loop at an arbitrary single point would suffice.

## What returns

The [shortening proof](ReturnBasisSquare.lean#L41) reduces the local walks to squares, recovering [commutation](ReturnBasisSquare.lean#L71) and [scalar square roots](ReturnBasisSquare.lean#L85) on the recovered chart. The [joint theorem](ReturnBasisConsequences.lean#L36) gives global angular return, exactly two phase orientations, and agreement of the compact table with its reconstruction from the hyperbolic interior. The [binary equivalence](ReturnBasisEntry.lean#L36) shows precisely when the reconstructed table gives back the input.

The [recording theorem](ReturnBasisEntry.lean#L40) stores the input, consequences and recording rule at each finite depth. Recording requires a proof of the proposition. It supplies no rule for assuming the proposition while proving it. A [closed example](ReturnBasisEntry.lean#L57) has repeated names and a strict extension at each finite stage. The unique stationary point in a given solution does not imply uniqueness of the entire solution. Deriving the local tests from mere preservation and strict extension of all previous comparisons, and selecting the complete classical complex spaces, remain open.

## Verification and limits

* The [inventory](basis-inventory.md) covers 86 theorem statements and nine definitions across 21 new Lean modules. All 95 axiom lists are empty. The [audit](basis-audit.json) follows the types and proof terms. The general results use 5,056 declarations including 3,835 proofs, without invoking the constructed field model. Only the closed example brings the model into the main proof set.
* The `geometric` dependency list contains 112 declarations including 53 proofs for isolation from noncoverage. The `isolated` list contains 119 declarations including 59 proofs for isolation and uniqueness from nonstationarity. The sole dependency from the chart modules in both lists is `dc_parallel_row`, a lemma about equal rows under a parallel relation. Both proofs precede scalar reconstruction, operator signs and the response law.
* The [kernel replay](basis-replay.log) checked 14,857 submitted declarations including 10,989 proofs plus 250 generated recursors. Both runs checked 15,107 declarations at trust level zero in an initially empty kernel environment and rejected a corrupted proof. The two inputs, logs and reports agreed byte for byte. The main replay uses no Mathlib, Drk, quotient primitive, opaque declaration, placeholder or standard Lean axiom. The elaborator, audit program and Lean's type theory remain part of the verification process.
* The [historical comparison](exact/README.md) is a separate experiment on the old Mathlib complex carrier. With quotient soundness at universe 1 available, all 35 selected statements together are equivalent to the existence of one asymmetric compact cubic reading. These conditional equivalences earn no unconditional credit. The [historical inventory](basis-history.json) retains 4,908 of 7,343 original statements with 2,435 still pending. These totals include helpers. Equivalence of a new statement to a collection of old ones under a premise does not remove that premise.

## Rechecking

The saved evidence and the pinned parent archive can be checked with Python alone.

```sh
python3 -B check_basis.py
```

A fresh main replay uses Lean 4.29.1 and the compiled parent modules on the paths in [lean.sh](lean.sh) and [lean_path.txt](lean_path.txt). The historical replay additionally requires the historical compiled workspace. The archive includes the sources and saved evidence. It omits the compiled workspaces.

```sh
ulimit -s 65520
python3 -B replay_basis.py
python3 -B exact/replay_exact.py
```
