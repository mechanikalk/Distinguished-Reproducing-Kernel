# Private follow-on: completeness dependency reduction

This is future work only. It changes no current canonical source, cache, manuscript, staging record, or main audit. `Helpers.lean` and `Candidate.lean` strictly compile against the physically frozen predecessor modules. The original completeness package remains unchanged.

## Verified improvement

The exact public statement of `children_from_derivations` is preserved for every binder, row, start, count and supplied family of existential child derivations. It builds the finite list with exact length and every successive literal instance. Explicit equality transport replaces simplification under functions. Its complete built-in axiom report is now `[]`, versus `[propext, Quot.sound]` in the original helper. This is an empty axiom-declaration closure within Lean; it is not elimination of Lean/Nat/inductive reasoning or Mathlib imports.

The candidate also gives pointwise membership proofs for closure of literal not-less and bounded syntax and removes the surrounding `classical` command. It no longer reaches `Finset.erase_insert_eq_erase`, the original shortest incidental Choice path. Both new closure helpers nevertheless retain standard-three-axiom closures because their types and supporting Finset implementation retain those dependencies. These two rewrites do not reduce the final completeness axiom set and are not promoted as doing so.

All four original public theorem types/universe parameters are preserved after ignoring binder names and expression metadata, with the same structural inference constant. All original fragment, closedness, freshness, valuation and truth hypotheses remain. The twelve candidate-owned declarations, including generated declarations, have two empty, five `[propext, Quot.sound]`, and five standard-three-axiom closures. The completeness endpoints remain standard-three-axiom. No old completeness theorem or inference equality bridge is used to obtain them.

## Exact type-origin boundary

A separate audit follows only the root theorem's **type** references, then full type/body references of their dependencies. For both old and candidate `traceSupported_complete`, it already finds the standard three axioms before inspecting the proof. The shortest recorded Choice path is:

`traceSupported_complete` (type) → `formulaRegisters` → `Finset.instUnion` → `Multiset.ndunion` → `Multiset.ndunion._proof_1` → `List.Perm.union` → `List.Perm.union_right` → `List.perm_insert_swap` → `Classical.propDecidable` → `Classical.choice`.

Fresh built-in queries independently report standard three axioms for `termRegisters`, `formulaRegisters`, `traceSupported`, and `TraceSupported`. The pinned sources expose the chain: `Drk/Papers/Logicality/FormulaScope.lean:13–25` uses finite-set union/erase; `Mathlib/Data/Finset/Lattice/Basic.lean:60–61` defines the union instance; `Mathlib/Data/Multiset/FinsetOps.lean:125–127` lifts list union with permutation proofs; pinned Lean `Init/Data/List/Perm.lean:466–471` supplies the permutation helper.

With these same constants referenced in the compiled theorem type, their measured axiom dependencies remain independently of changes to that theorem's proof. This is an implementation/dependency observation, not a logical lower bound, impossibility theorem, or claim that Choice is mathematically necessary for finite syntax.

## Separate semantic boundary

The exact old `number_boundedAt` is retained. Its forward use turns the source negated-existential encoding into truth of every bounded row; its shortest Choice path goes through generated simplification to `Classical.not_not`. No decidability/stability premise is added and arbitrary supported rows, including rows with unbounded existential quantifiers, are not restricted. Other incidental proof paths also remain, for example `formulaRegisters_substituteNFormula` → `Finset.erase_union_distrib` → classical contradiction. The diagnostic traversal that stops at `number_boundedAt` still reaches Choice; it is explicitly not an axiom-elimination proof.

## Concrete possible next split

A next syntax-only package could define `termUses i a : Bool` by literal false/reference equality/Boolean-or for plus and times; define list-valued free registers using append and filtering bound indices (without Finset/quotient union); and copy the exact recognized shape matcher using these structural guards. Its executable definitions and direct substitution/closed-evaluation facts can then be audited independently. Universal all-syntax correspondence to the existing `termRegisters`, `formulaRegisters` and `traceSupported` would retain the old constants' standard dependencies as compatibility theorems. The old statements would remain compatibility APIs; this cannot honestly make their unchanged compiled closures empty.

Such a split has not been implemented here. Even with constructive syntax, the current full supported-fragment semantic completeness still needs its existing bounded-row double-negation step to be separately analyzed. Dropping rows, adding a truth oracle, adding decidability assumptions, or assuming an already accepted certificate would change the task and is not proposed.

## Possible adoption

The finite-child proof is the small verified improvement worth considering in a later checkpoint. The full two-file candidate preserves the surrounding argument and makes the closure routes inspectable, but its global axiom set remains unchanged. Any canonical adoption must receive a fresh coherent build and audits; this private package is not part of the current main counts.
