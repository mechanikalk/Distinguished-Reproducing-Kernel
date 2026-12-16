# Decoder agreement and certificate acceptance

The preceding decoder audit left 21 historical names in its `selection.inspect` list. All 21 now have checked proofs under their original qualified names. The [index](accept-index.md) links each to its proof. The [audit](accept-audit.json) records this exact set in `newly_proved`, the printed historical signatures in `reproduced`, and the dependency set for each root in `paths`.

## How the proofs work

[Accept.lean](Accept.lean) proves `budgets` for two recursive computations at once. The left case decodes a trace proof and the right case decodes a list of children. The constructive decoder and the historical recursive function may use different fuel amounts. Once both exceed the input code, induction and strict decreases at the recursive calls give identical outputs. This covers every natural input, including all rejection cases.

[Tree.lean](Tree.lean) supplies a local version of the trace agreement argument shared with the trace supplement. Induction on the internal fuel of `WellFounded.Nat.fix.go` compares recursive calls pointwise. It avoids function extensionality. The two Lean fragments combine with earlier proofs from the pinned archives. The self-contained source used for elaboration in the historical workspace is [accept-input.txt](accept-input.txt). The fragments need that prelude and its imports.

The 21 results break down as follows.

* Four simultaneous decoder consequences cover proofs and child lists, with explicit and canonical fuel.
* Four results compare the two Boolean checkers on every pair of codes, characterize acceptance, transfer soundness to arbitrary valuations, and characterize encoded witnesses.
* Thirteen results transfer acceptance to cubic, power, projection, projector, product and incidence certificates, read product equality from accepted codes, and check both distributive laws for the compatible expressions. Two of the historical names have the same cubic acceptance statement.

## Verification and scope

Run the portable check from the directory containing `PairExpansion.zip`.

```sh
python3 -B accept/check_accept.py
```

This checks the saved evidence offline, rebuilds the exact combined input, verifies the pinned chain of four archives and compares the 21 names and signatures with the earlier inventories. It requires only this folder, the sibling archive and Python's standard library.

A fresh kernel check uses the historical workspace with its existing compiled modules, the prior script-limits environment and the local Lean 4.29.1 toolchain configured in [archive.py](archive.py).

```sh
python3 -B accept/replay_accept.py
```

The default run compares its results to the saved evidence. The optional `--save` switch overwrites the generated replay evidence. The offline checker pins the reviewed evidence separately.

The elaborator reads each original type. Before replay, 63 proofs receive replacement bodies with identical Lean type expressions and universe parameter lists. These comprise the 21 new historical proofs and 42 earlier supporting proofs for natural numbers and recursion decreases. The fresh kernel starts with zero imports and trust level zero. The replay preserves the old definitions, checks the resulting proofs under the old names, and rejects a deliberately corrupted proof of checker agreement.

* All 184 roots have empty axiom lists, including 174 theorem roots and 10 definitions. The direct closure contains 1,492 declarations including 584 theorems.
* Adding the recording machinery gives 6,181 submitted declarations and 114 additional recursors, for 6,295 checked declarations. The [log](accept-replay.log) records all three membership checks for each of the 4,080 proofs in this combined replay. These counts include dependencies, earlier work and intermediate results.
* This historical comparison still uses 273 Drk, five Mathlib and four Batteries declarations. The [external inventory](accept-external.md) lists them. Each is replayed from its declaration. The Mathlib entries are `Nat.pair`, `Nat.unpair`, `Function.update`, `Function.update_self` and `Function.update_of_ne`.

The result concerns the specified arithmetic proof language, decoder and certificates. Membership records the exact statements proved, including their hypotheses. It does not establish the geometric selection of CH²/CP², a derivation of Lean's logic from the datum or elimination of every historical library dependency.
