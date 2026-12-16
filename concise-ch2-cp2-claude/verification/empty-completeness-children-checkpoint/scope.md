# Minimal child-helper proof replacement

This canonical-ready private candidate changes only the proof body of `Concise.ConstructiveCompleteness.children_from_derivations`. It copies the already checked finite-list proof from the frozen next-completeness package. Imports, comments, theorem headers and every other source byte are unchanged. No closure helper or new declaration is added.

Every binder, row, starting numeral, finite count and supplied existential child-derivation premise remains exact. The proof uses explicit equality transport to align the tail indices and derive the actual checker conjunction. It does not add an accepted-certificate premise, omit a child, restrict row syntax, or claim extracted proof search.

The target helper's built-in axiom list drops from `[propext, Quot.sound]` to `[]`. All ten module-owned declarations are independently checked with the built-in collector and the exact memo collector; the other nine axiom sets are unchanged. Raw compiled exports preserve all ten types, universe lists and kinds exactly, and all nine other proof bodies exactly, with no namespace/binder/metadata normalization. The existing four completeness routes and old-proof exclusions remain checked.

The complete recognized-fragment theorems still retain the standard three axioms. Their old `formulaRegisters`/`traceSupported` constants carry finite-set implementation dependencies in the theorem types, and the arbitrary bounded-row semantics retain the separate classical double-negation step. This one proof improvement makes no global completeness, whole-geometric or foundational-elimination claim. Lean/Nat/induction and Mathlib-using imports remain.

The physical baseline sources and artifacts were rehashed after all checks. No main source, cache, umbrella, checker, manuscript, ledger, or original v2 file was written. Canonical integration and its fresh complete audit remain root-owned.
