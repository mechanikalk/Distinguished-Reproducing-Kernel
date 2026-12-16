# Conditional recovery of the two constructive search statements

[Search.lean](Search.lean#L1085) proves both historical conclusions for an arbitrary solution `rf_solution Q e K L` under the simultaneous hypotheses `rv_return K` and `Range.Unique K`. A second route replaces `rv_return K` with `pm_local K e` via `pm_local_iff`. The two original ledger entries remain `open_search`. Neither route establishes that all solutions satisfy its hypotheses.

- [Direct statements](Search.lean#L1123) retain the support, closedness, register assignment and truth assumptions in their original order. The conclusion is existence of a trace proof accepted by the constructive checker.
- [Local statements](Search.lean#L1135) use the condition that all nonnegative cuts below one interior bound in some admissible frame are represented.
- [Recording](Search.lean#L1115) places the conjunction in the two tables at every pair of finite recording depths under the direct hypotheses. These hypotheses remain in scope.

## Proof

The growing-history condition represents common upper comparisons of bounded growing histories by a single point. Radial uniqueness means any two nonempty fixed sets of the comparison operation agree pointwise. On a solution satisfying the first condition, `rv_radial_cost` makes radial uniqueness equivalent to `hr_lpo`, the limited principle of omniscience for decidable predicates on the natural numbers.

[Structural induction](Search.lean#L1085) gives a disjunction between truth and falsity of each arithmetic formula at each assignment. Natural number equality gives the atomic case. At an existential binder, apply the search principle to the body at each possible register value. This is a proof in `Prop`. It does not supply an executable decision procedure for arbitrary arithmetic truth.

The resulting disjunction removes double negation on instantiated bounded rows in the earlier constructive builder [scClean_build](Search.lean#L967). Its identity specialization constructs actual proof existence. The support and closedness equivalences then give the second historical statement. No original completeness proof or additional search premise occurs in this derivation.

## Historical identity and dependencies

The only explicit proof import is `ReturnProdLine`. [Source provenance](provenance.json) records the file hashes and inclusive ranges used to recover the syntax, semantics, checker and supporting arguments. The ranges refer to the original workspace. Paths beginning with `v2/` are relative to the FPL root, `Concise/` to the concise project, and `work-intrinsic-` to its verification directory. The slices use `Nat` in place of `ℕ` and omit an unused namespace opening. The two old theorem proofs starting at lines 317 and 420 of `ConstructiveScopeCompleteness.lean` are excluded. The arithmetic namespace retains its original Drk name locally. The register update operation is implemented locally with dependent equality transport, reproducing the historical `Function.update` operation. No Drk, Mathlib or Batteries module is loaded.

[original-audit.json.gz](original-audit.json.gz) is a compressed byte copy of the earlier observed-return search audit. The earlier audit compared the actual Lean type expressions of `Concise.ConstructiveScope.derivation` and `Concise.ConstructiveScope.complete` to two proposition bodies. The present [audit](Audit.lean) checks those same bodies against the archived expression representations. It also strips exactly the five geometric parameters and three hypotheses from each of the four literal theorems and checks the remaining expression against the corresponding body and archived representation. The original theorem names are absent from the elaboration environment. This is an exact statement comparison with locally rebuilt definitions. It does not establish identity of every implementation detail in the two environments.

The direct proof and its recording avoid both field-model namespaces in their transitive dependencies. The local route additionally reaches 562 declarations in these namespaces through `pm_local_iff`. They are included in the kernel check. No field instance is a hypothesis of either route.

## Verification

Run `python3 -B check_search.py` from this directory to verify the hashes, input reconstruction, statement comparisons, closure inventories and saved evidence. This check uses only Python's standard library and this directory. It does not re-run Lean.

Run `ulimit -s 65520` and then `python3 -B replay_search.py` to reproduce the evidence on the original workspace. Fresh replay uses `../lean.sh`, the local Lean 4.29.1 toolchain, predecessor object files on that wrapper's path and `../ReturnProduct.zip`. The script follows the nested predecessor chain in memory and confirms the historical audit against the archived bytes. It adds `import Lean` for the audit commands and appends the audit and original targets to the proof source in memory.

All eight theorem roots [report empty axiom lists](search-replay.log). The replay submits 8,539 declarations including 6,308 theorems to a fresh kernel with zero imports and trust level zero. The kernel generates another 112 recursors, giving 8,651 checked declarations. It rejects a corrupted proof. The [report](search-audit.json) records the exact four comparisons. The [closure inventory](closure.json.gz) lists declaration names, owning modules and kinds. Each root's indices are zero-based positions in the entries list. A second run must reproduce the evidence byte for byte after decompression.
