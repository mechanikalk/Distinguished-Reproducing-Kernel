# Structural Trace checker checkpoint

This is an independently compiled scratch extension of the frozen OptionLeafCore / ConstructiveBridge checkpoint. No original or main project source, checker, membership definition, Lake artifact or document has been changed. This extension retains every constructor of the inherited TraceProof syntax; it is not a supported-fragment checker.

## What changed

`TraceInference.lean`, namespace `TraceInferenceConstructive`, implements the inherited seven TraceProof clauses and the nested list checker with explicit mutual **structural** recursion. The base case uses the previously checked constructive NProof inference. The bounded case preserves the literal conditions `k ≠ i`, `children.length = B + 1`, and exact inference of the substituted row at each successive numeral. A closed bound must still evaluate successfully. The new `check` compares the complete inferred formula with the supplied formula.

`infer_eq` proves equality of Option results with inherited `inferTraceProof` for every old TraceProof value. `children_eq` quantifies every binder, row, starting numeral and list, not only lists starting at zero. `check_eq` is Boolean equality with inherited `checkTraceProof`; `accepted_exactly` supplies its acceptance proposition. Rejection is therefore preserved as well as acceptance. The old implementations remain unchanged.

## Checked foundations and execution

Fresh pinned Lean `collectAxioms` was applied to all 24 declarations owned by the compiled TraceInference module, including private and generated declarations. There are 14 theorem constants. Twenty declarations have empty axiom lists. The four universal equivalence/acceptance theorems retain `propext`, `Quot.sound` and `Classical.choice` through the old inference they compare against. All three executable entry points (`infer`, `checkChildren`, `check`) have empty axiom lists. Their actual type/body dependency graph has 392 nodes and excludes the old inference/checking definitions and semantic interpretations listed in `trace-routes.json`. It does include the constructive NProof checker, actual closed-value evaluator, formula substitution and bounded formula construction.

Both the module and audit were run with pinned Lean 4.29.1 and warning-as-error enabled, using temporary outputs and the main library read-only. The audit's executed examples returned `true` for a base reflexivity proof, `true` for a two-row bounded proof, and `false` when the second row had the wrong numeral. These are code-generation checks, not substitutes for the universal equality proofs.

The initial direct-recursion implementation via `TraceProof.rec`/`rec_1` typechecked but Lean's executable compiler rejected those recursors. Its abandoned source is retained as `TraceInference.recursor-attempt.lean` for provenance and is explicitly not a verified executable artifact. The final implementation uses `termination_by structural` with ordinary matches; its equivalence theorem can still use the recursor in proof terms. This supersedes the earlier assessment's suggestion to use the recursors directly for executable Trace inference. It avoids the inherited size-decrease proof dependencies without replacing the accepted calculus.

## Exact boundary

The new file still imports unchanged native modules and thereby Mathlib. Empty dependencies of selected executable constants are distinct from an Init-only import environment, an axiom-free compatibility theorem, or foundation-free mathematics. Nat, inductive types, recursive definitions, equality and Lean's kernel remain the foundation. The generated `_unsafe_rec` compilation helpers are part of Lean's ordinary structural-recursion code generation; no user unsafe declaration, axiom, sorry or native_decide proof is introduced.

Numeric encoders, numeric decoders, `checkNProof`, `checkTraceProofCode`, `SolutionMembership.ProofMember`, semantic soundness and model interpretations are not replaced by this checkpoint. Existing solution members still use the unchanged raw-code checker and retain its dependencies. A future integration needs universally exact encoding/decoding replacements and a preserved raw-code acceptance interface before it can reduce the actual membership route. Codec equivalence must cover every numeric input, not only encode/decode round trips. No claim is made that classical axioms are mathematically necessary for finite checking, or that removing library imports would eliminate foundations.

## Independent review

Agent source_mapping independently checked all seven inherited clauses, literal bounded guards, every-child traversal, arbitrary-start child equality, and exact acceptance/rejection. Review passed with no edits. The review explicitly separates this tree-level replacement from numeric code and existing ProofMember semantics.

The first manifest and all of its artifact hashes were rechecked unchanged before this extension was frozen. `trace-manifest.json` records the separate source, compiled artifact, exhaustive reports, exact commands, source provenance and boundary. No further extension is included in this checkpoint.
