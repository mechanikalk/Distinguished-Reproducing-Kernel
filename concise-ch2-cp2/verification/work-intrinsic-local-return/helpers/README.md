# Historical helper proofs

[Helpers.lean](Helpers.lean) supplies new proofs for **112 of 265** generated helpers omitted from the earlier list of 37 named targets. The [index](helpers-index.md) links each replacement to its source line. Those 112 names include repeated statements. The proofs have no new hypotheses. All 116 source theorems, including four supporting lemmas, have empty Lean axiom lists.

| Historical names | New proof |
|---:|---|
| 52 | Direct witnesses for 32 `NeZero` and 20 `Nat.AtLeastTwo` instances |
| 2 | `Finite (Fin 3)` via the identity equivalence |
| 40 | Bounds, decreases and contradictions for the codecs, scope checks and other natural number calculations |
| 11 | Set membership equalities by definitional reduction |
| 7 | Equations, induction and support for `traceSupported`, `nonzeroPremises` and `checkExistence` |

Eight of the arithmetic helpers have names under `FourFamilySelection`. Their statements involve natural numbers alone. This work uses no classification of geometric families.

## What was checked

The [history](helpers-history.json) contains all 265 original signatures and their axiom lists from the nested `PairedRecovery.zip` in [MotionFrame.zip](../MotionFrame.zip). The earlier 37 names are excluded. For the 112 names replaced here, 69 old proofs used `propext` alone, 41 used it with `Quot.sound`, and two used both plus `Classical.choice`.

The elaborator `helperType%` reads only a declaration's type. Lean compared the new and historical type expressions and universe parameter lists for exact equality. A fresh zero-trust kernel replayed the proof dependencies without imports. A second branch checked all 112 original names afresh, each with its original type and a reference to the new proof. No declaration from the old list of 2,718 axiom-dependent proofs occurs in the submitted closure.

* The 116 source theorems use 1,032 declarations including 341 theorems. This historical supplement still uses [57 external declarations](helpers-external.md) from Drk, Mathlib and Batteries. Of the 112 replacements, 55 have no dependencies from those three libraries.
* With the recording support included, Lean replayed 5,742 declarations including 3,858 theorems and generated 142 additional recursors. The kernel rejected a deliberately corrupted proof. The [log](helpers-replay.log) gives the three membership checks and their scopes. These counts overlap earlier replays.
* The [audit](helpers-audit.json) includes declaration types, per-theorem dependency sets and restored names. The separate restoration branch adds 112 names outside the membership count. Recording follows proof checking and does not supply proof terms.

The remaining **153** helpers comprise 147 `_simp_` names and six `.injEq` names. For each one, Lean verified that its conclusion after opening the binders is an equality of propositions and the two sides did not pass `Meta.isDefEq`. This test leaves open whether another proof exists. A logical equivalence alone would change the historical type.

## Rechecking

From the containing `work-intrinsic-local-return` directory, run `python3 -B helpers/check_helpers.py`. The offline check requires only this directory and the pinned `MotionFrame.zip`. It verifies the saved reports, source checksums, historical signatures, dependencies, negative control and membership records. It also reconstructs the [combined Lean input](helpers-input.txt) byte for byte.

To repeat the Lean kernel run in the original workspace, use `python3 -B helpers/replay_helpers.py`. This requires the pinned libraries, Lean 4.29.1 and the recording modules from `work-intrinsic-script-limits`. It reads the earlier build and compares fresh results with the saved files. The optional `--save` flag regenerates the evidence in this directory.
