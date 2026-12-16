# Repairing proof dependencies inside historical statements

Of the 2,416 historical theorem types with axiom dependencies, **42 now check without axioms** in a separate kernel. **15 of those have proofs under their original names**. The [index](types-index.md) separates the 11 replacement proofs, four unchanged proofs and 27 statements still awaiting proofs.

## How a theorem type acquired an axiom

For example, the old cubic degree statement uses `Matrix.vecCons`. Its finite index construction refers to an instance of `NeZero` whose proof used `Nat.succ_ne_zero`. The historical proof of that elementary inequality used `propext`. Constructor disjointness proves the inequality directly. The two degree proofs then check by examining the ten indices.

[Repair.lean](Repair.lean) also proves a strict division bound from the existing quotient and remainder identity, proves negation of zero from a monoid law and supplies 16 strict decrease proofs for inference and encoding of proof trees. These 19 supporting changes replace theorem bodies alone. They cover all 24 statements whose previous type used only `propext` and 18 trace statements whose type used all three standard axioms.

## What the kernel verified

The older compiled library supplies the exact type expressions and universe parameters during elaboration. In a fresh environment each of the 30 changed theorems keeps its original name, type and parameters. Its new body references a separately proved theorem of exactly the same type. All old computational definitions are unchanged. Four historical proofs check verbatim.

For the other 27 statements, the replay places the original type expression directly in a new definition of type `Prop`, compares the stored expression and universe parameters, and checks that the historical theorem itself is absent. Nine are equalities of propositions whose sides failed Lean's definitional equality test. The other 18 concern trace checking and encoding. None of these 27 statements was used as a proof.

* The [kernel report](types-audit.json) includes the 42 historical signatures, declaration types, individual dependency sets and axiom lists in the fresh environment. The 102 roots comprise 41 new theorems, 30 checked replacements, four unchanged historical theorems and 27 statement probes. Their union uses 1,189 declarations, including 313 proofs and [275 external declarations](types-external.md) from Drk, Mathlib and Batteries.
* With recording support, the empty kernel at trust level zero accepted 5,901 submitted declarations, including 3,831 proofs, and generated 135 additional recursors. It rejected a corrupted proof. The [log](types-replay.log) records the three membership checks for all 3,831 proofs. These counts overlap other replays. Membership follows proof checking.

## Remaining dependencies

The [compressed graph](types-graph.gz) records 45,393 declarations and 1,005,413 directed dependency edges. Each [statement report](types-blockers.json) gives every affected direct dependency in `first`, one shortest original path per axiom in `paths`, and the residual axiom list in `after`. The original dependency sets agree with all 2,416 archived entries. The 2,374 unrepaired types retain all three axioms in 2,371 cases and `Quot.sound` with `propext` in three.

For diagnosis, `withoutTheoremBodies` suppresses theorem bodies while retaining their types and all computational definitions. This graph test counts which dependencies would still remain even if one could replace every proof. It supplies no proof.

| Axioms still reachable in that test | Unrepaired types |
|---|---:|
| `Classical.choice` | 1,438 |
| `Classical.choice` and `Quot.sound` | 501 |
| `Quot.sound` | 9 |
| None | 426 |

A separate reachability test in the same graph finds a quotient primitive in 2,334 of these 2,374 types. Of the remaining 40, 39 have all their surviving axiom paths passing through a set of [32 decoder proofs](types-index.md#decoder-proofs-for-further-investigation). This identifies further work. It does not establish logical necessity of any axiom.

## Rechecking

From the parent directory, run `python3 -B types/check_types.py`. The offline checker needs just this folder and [LocalReturn.zip](../LocalReturn.zip). It rebuilds the inventory from the compressed graph and the nested archives, reconstructs the [Lean input](types-input.txt) and checks the saved replay evidence.

A new Lean run in the original workspace requires the pinned libraries and Lean 4.29.1. Use `python3 -B types/replay_types.py` for the kernel replay or add `--graph` to repeat the complete graph extraction as well. The optional `--save` flag refreshes generated evidence in this directory.
