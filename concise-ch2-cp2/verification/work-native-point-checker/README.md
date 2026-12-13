# Proof checking on points

[The solution](NativeCheckerSolution.lean) folds two more statements into
each checker address of the [countable system](../work-native-polar-positivity/README.md).
One describes the precise comparison between point scripts and the previous
numbered scripts. The other gives the point calculus its own soundness and
completeness theorem.

## A direct proof without the numbered checker

A rule has a finite list of input points and one output point. A script lists
keys, one point per instruction. [Lookup](NativeCheckerLanguage.lean) starts
at the origin and follows unit additions to identify the selected row.
Membership combines equality tests by the geometric OR gate. Coverage uses
the geometric AND gate. A successful instruction adds its output to the
available points. The final test requires all target points to be available.

[Direct soundness](NativeCheckerGates.lean) follows from the readings of
these gates. It applies to every assignment of propositions to points that
respects the rules, including programs with symbols away from the marked axis.

[The converse](NativeCheckerReach.lean) uses a particular assignment. A point
satisfies it when a finite replay can reach that point. Replays remain valid
when more inputs are supplied. We can therefore concatenate proofs of all
premises and apply the rule. This makes reachability closed under every
instruction. Any semantic consequence holds for this assignment, giving a
script for all the requested targets.

The theorem `point_iff` uses pencil moves, reflection and projection. Rule
symbols and initial inputs must lie on the marked axis, where the geometry
provides an equality alternative. Targets can be arbitrary. The proof has
no dependency on the numbered checker, numeral encoding, `Pressure` or
`Three`. It is a theorem about the existence of scripts in a relation.

## Comparison and recovery

* [Numbering](NativeCheckerEncode.lean) uses finite witnesses to place
  addresses on the axis. [Cancellation](NativeCheckerSignals.lean) proves
  that two numeral points coincide exactly when their indices do.
  [A successful lookup](NativeCheckerLookup.lean) forces the key to be a
  numeral even without a prior encoding of the program.
* [Replay](NativeCheckerReplay.lean) agrees script by script with
  `LocalCheck.check` for an encoded question and table under `Three`.
  Every successful point script has a unique reading as a list of numbers.
  Allowing arbitrary point scripts thus introduces no extra accepted question.
* [Verified](NativeCheckerStrength.lean) collects the translation and its
  proof obligations. [Names](NativeCheckerReturn.lean) interpret each
  encoded point as its proposition. [Repair](NativeCheckerRepair.lean)
  exhibits the encoded program, the true inputs, the validity of every
  instruction, an accepted one-key script, and the absence of its output
  point from the input list.
* In [the final module](NativeCheckerSolution.lean), `certificate_at` adds
  both `Verified` and the direct criterion to each preceding certificate.
  `unchanged` proves agreement at every address for any marked relation.
  `fixed_iff` identifies the same solutions as the prior joint geometric
  conditions. `fold` uses only earlier addresses as inputs. `feedback`
  applies the point repair to every listed rule, including the added
  verification rules.

A repair omits the conclusion and keeps the instruction. Its validity is
proved separately. The prior addresses already suffice to derive the joint
geometric conditions, so this construction does not independently supply
those conditions or the existence of a marked model. The added propositions
are part of the interpretation. Lean still supplies the meaning of a proof,
types, equality, list and induction rules. Point script acceptance is a
relation in Lean. An empty axiom list does not remove the metatheory.

## Verification

From this directory on the recorded host, run

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The [theorem index](theorems.json) lists 78 explicit theorems, including
13 private. All 162 declarations in these 13 modules have empty axiom lists.
[The audit](core-owners.json) rejects new axioms, inherited axiom references,
Mathlib and Drk. The rebuild compiles fresh local modules against pinned
predecessor artifacts, then regenerates and compares the inventory.

[Dependency checks](boundary.json) cover all 65 public theorem proofs and
statements. The twelve named arithmetic exclusions apply to 47 proof roots.
Lean's generated proofs can use Boolean and natural number machinery,
including in list case analysis. The comparison with the countable system
also uses its index arithmetic. The predecessor's four results with
nonempty axiom lists remain outside these proofs.
