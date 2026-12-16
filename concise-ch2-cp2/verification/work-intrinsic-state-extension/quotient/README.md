# Historical types, quotient primitives and quotient soundness

The [prior archive](../GrowthClosure.zip) marked 2,335 historical names as `open_types`. This supplement proves **one** of them. The remaining **2,334** all depend on Lean's primitive quotient type when the original computational definitions are kept.

## One exact proof

[Bottom.lean](Bottom.lean) proves `Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_3` with the original type, name and universe parameters. For a semiring acting on an additive commutative monoid, membership of `x` in the bottom submodule is definitionally equal to `x = 0`. Thus reflexivity proves even the equality of the two propositions.

Two earlier proofs hidden in the instance definitions used extensionality. The new proofs substitute zero for the input elements, apply addition by zero and scalar multiplication by zero, and preserve both definitions verbatim. These supporting proofs are `AddSubmonoid.instBot._proof_1` and `Submodule.instBot._proof_1`. The [report](quotient-audit.json) counts only the historical target in `newly_proved`.

The first kernel started empty with zero imports and trust level zero. It accepted 5,323 submitted declarations, regenerated 142 additional recursors and rejected a corrupted proof. All six roots have empty axiom lists. The [log](quotient-replay.log) covers three membership checks for each of the 3,654 proofs. The direct closure includes [166 historical Mathlib declarations](quotient-external.md). It contains no quotient primitive.

## Which paths survive proof replacement?

[The graph report](quotient-paths.json.gz) contains per-name results. Recompute them offline with [check_quotient.py](check_quotient.py). It reads the pinned graph from `PairExpansion.zip` inside `GrowthClosure.zip`, with 45,393 declarations and 1,005,413 edges.

Start from the constants in each historical type. Suppress every edge supplied only by a theorem body. Keep all theorem types, definition and opaque bodies, inductive families and constructors. A surviving path is a dependency that replacing theorem bodies alone cannot remove while preserving all other declarations. It says nothing about an alternative definition or the logical independence of an axiom. A path disappearing under this test supplies no replacement proof.

| Reachable principle | Historical type including all supporting proofs | Suppressing theorem bodies |
|---|---:|---:|
| `Classical.choice` | 2,332 | 1,939 |
| `Quot.sound` | 2,335 | 510 |
| `propext` | 2,335 | 0 |

After this suppression, 2,334 statements still reach `Quot`, 2,316 reach `Quot.mk`, 2,261 reach `Quot.lift` and none reaches `Quot.ind`. These counts overlap.

| Surviving axiom paths | Types |
|---|---:|
| Choice alone | 1,438 |
| Choice and quotient soundness | 501 |
| Quotient soundness alone | 9 |
| No surviving axiom path, with a quotient primitive | 386 |
| No surviving axiom path or quotient primitive, now proved | 1 |

All 1,939 surviving choice cases reach `Classical.propDecidable`. The 510 quotient soundness cases have seven immediate users of `Quot.sound`, including `Quot.rec` and `Quot.recOn`. Eight of the nine statements with only a surviving `Quot.sound` path use finite-set decidable membership through `Multiset.decidableMem`, `Quot.recOnSubsingleton` and `Quot.rec`. The ninth is `Concise.ArbitraryHermitianGeometry.wedge.eq_1`, with a path through `FreeAlgebra.instAlgebra._proof_1`. The sets of immediate users overlap.

In the compressed report, `immediate_axiom_uses` lists every applicable final edge and its historical names. `without_theorem_bodies` gives the exact sets for each endpoint and `paths` gives one shortest witness per reachable endpoint, beginning with a constant in the statement. `frontier_proofs` lists historical axiom-dependent theorem obligations encountered by the 386 candidates, including dependencies in theorem types.

## What a second fresh kernel accepted

[The separate replay](boundary-input.txt) used Lean's primitive `quotDecl` in an empty kernel. It admitted `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` without any axiom declarations. `Quot.sound` remains a separate axiom. The kernel checked all 120 original declarations in the pinned graph that reach a quotient primitive and have no original axiom dependency. They include the four primitives, 49 theorems and definitions such as `Multiset` and `Quotient.lift`. All 120, plus the six new definitions and 20 new theorems, returned empty axiom lists.

The kernel also checked the 591 axiom-free constants that occur directly in these 2,334 statements, along with their dependencies. It checked the recording machinery as well. The [report](boundary-audit.json) records 8,092 checked declarations and three membership checks for 4,258 proofs. The two replays overlap and their counts should not be added.

The test submitted each exact historical type as the body of a separate definition of type `Prop` with the original universe parameters. **None of the 2,334 types checked in this environment.** Each was missing at least one original dependency. The complete list per statement is in `blocked`, cross-checked against the archived graph. This tests the available proof bodies. It does not rule out further replacements for the 386 candidates. No historical proof was inferred from a failed type check.

## The remaining 386 candidates

* 332 involve Cauchy sequences and rational arithmetic alone among the two families below. A further 38 also involve multiset predicates. All 370 share 113 currently axiom-dependent supporting theorem obligations, listed in `common_cauchy_proofs`.
* The other 16 involve multiset predicates without the Cauchy dependency. Together with the overlap, 54 use `Multiset.Nodup._proof_1`.

[Boundary.lean](Boundary.lean) imports the *types* of five multiset proof obligations into new propositions. The replay checks each expression and universe parameter list against the exact historical target and verifies absence of the historical proof. The new results delimit the work needed.

* The obligations for union and erasure are each **equivalent** to quotient soundness restricted to list permutations over types with decidable equality. Taking the union with an empty list recovers this restricted soundness. Erasing a newly prefixed head does the same. In the opposite direction the Lean proofs derive permutation compatibility of both algorithms by induction.
* The obligations for membership, absence of duplicates and adjoining a head are each equivalent to preserving the corresponding equality under a single adjacent swap in arbitrary list context. Membership and absence of duplicates require equality of propositions.
* Five concrete tests use the two orders of `true` and `false`. The kernel accepted reflexivity on identical terms and rejected it for each swapped conclusion. This only excludes reflexivity as a proof of those equalities.

These results characterize the obligations. They supply neither a proof of the restricted soundness principle nor a general impossibility theorem. The support definitions and conditional equivalences contribute zero recovered historical names.

## Recheck

From the directory containing `GrowthClosure.zip`, the portable check needs Python's standard library.

```sh
python3 -B quotient/check_quotient.py
```

The following commands rerun both kernels in the historical workspace. They need the existing compiled modules and the Lean 4.29.1 installation configured in [archive.py](archive.py).

```sh
python3 -B quotient/replay_quotient.py
python3 -B quotient/replay_boundary.py
```

The default compares fresh results to saved evidence. The optional `--save` switch overwrites replay evidence. Running `python3 -B quotient/survey.py` regenerates the compressed path report. The offline checker pins the reviewed evidence separately.
