# Historical type check

The input is the 2,435 open names in the local-squares signature ledger. The checker reads the compiled historical library. It does not modify the library or reclassify any historical name as proved.

Run `sh check.sh` here with the pinned Lean 4.29.1 compiler and the existing compiled project. `Fast.lean` starts at the constants of each theorem **type**, then follows the bodies of declarations mentioned in that type. `audit.py` computes paths to axioms, Mathlib and Nat or Bool. The witnesses in `type-audit.tsv` begin at references in the type. The historical proof itself is excluded unless reached through a dependency.

| Finding | Names |
|---|---:|
| Type depends on a declared axiom | 2,280 |
| Axiom-free type, generated equality of propositions, Mathlib present | 75 |
| Axiom-free type, generated equality of propositions, Mathlib absent, Nat or Bool present | 61 |
| Axiom-free type, generated equality of propositions, Mathlib, Nat and Bool absent | 17 |
| Axiom-free type, historical completeness statements using Function.update, Nat and Bool | 2 |

`Targets.lean` rechecks the joint closure of the 155 axiom-free types. Opening their binders leaves 153 equalities of propositions. The elaborator's definitional equality test succeeds for none of these. This rules out direct reflexivity under that check. It is not an impossibility theorem for other proof methods.

`HistoricalEqualityBoundary.lean` proves the consequence of one strict target. The original generated proposition implies dependent function extensionality. Replacing its equality between propositions with a biconditional would still require dependent function extensionality. These are conditional results and leave the original target open.

The historical completeness pair has just one Mathlib declaration in its type dependencies, Function.update. For the existing reduction of the witness extraction problem see `../work-intrinsic-motion-frame/replace/Scope.lean` near scClean_search_iff.
