This scratch audit separates executable native checking from the complex model interpretation. It does not claim that the whole CH²/CP² construction, the unchanged code checker, or Lean's foundations have become axiom-free. No main, original, documentation, or checker source was edited.

The pinned environment is Lean 4.29.1, commit f72c35b3f637c8c6571d353742168ab66cc22c00. The existing `docs/foundations-audit.md` and `verification/inherited-checker-axioms.json` already identified the principal implementation paths. Fresh inspection confirms them: all 25 narrow reports in `inherited-paths.json` match fresh built-in `Lean.collectAxioms`, and the existing seven recorded checker reports agree exactly. The graph follows the pinned collector's actual type/body/constructor policy without namespace pruning; it contains 3,585 reachable declarations.

| Actual declaration | Fresh axioms | Interpretation |
| --- | --- | --- |
| `closedValue`, `substituteA`, `substituteEquation` | empty | These computations already need no declared axioms. |
| `instDecidableEqATerm`, `instDecidableEqNFormula` | empty | Syntax equality is already constructive. |
| `checkClosed`, `checkClosedNe`, `inferAProof`, `inferNProof` | `propext` | Sparse two-option leaf matching introduces an implementation dependency. |
| `inferTraceProof`, `encodeTraceProof` | standard three | Generated mutual-recursion termination proofs add dependencies. |
| `decodeTraceProof`, `decodeATerm`, `decodeNFormula`, `checkTraceProofCode` | standard three | Numeric descent proofs and inherited components retain dependencies. |
| `encodeATerm`, `encodeNFormula`, `Nat.pair`, `Nat.unpair` | empty | The executable coding primitives themselves do not require the axioms in their correctness/bound lemmas. |
| `Nat.unpair_left_le`, `Nat.unpair_right_le` | standard three | These particular library proofs carry classical/extensional dependencies. |

Here “standard three” means exactly `propext`, `Classical.choice`, and `Quot.sound`, not ZFC assertions or a statement about consistency strength.

The actual owning files are:

- `Drk/Papers/Logicality/NativeArithmetic.lean:107–130`: complete `ATerm` syntax, closed evaluation, substitution. Its earlier complex section semantics are separate declarations.
- `ArithmeticProofChecking.lean:16–20,46–69`: closed equality and full eight-constructor arithmetic proof inference.
- `QuantifiedProofChecking.lean:90–114`: full seven-constructor quantified proof syntax, closed inequality, and inference.
- `BoundedProofChecking.lean:44–80`: `TraceProof`, its list of children, and mutually recursive inference with explicit size-based termination.
- `TraceProofCoding.lean:12–73,130–133`: trace/list encoding, numeric decoding, and the raw-code checker.
- `NativeQuantifiers.lean:45–65`: formula syntax versus numerical/native model meanings.

All these paths are under `/Users/socrates/projects/physics/fpl/concise-ch2-cp2`. Exact source hashes are in the manifest. The primitive pairing definitions and bound proofs are in `.lake/packages/mathlib/Mathlib/Data/Nat/Pairing.lean:38–46,98–110`.

Representative confirmed dependency paths are:

1. `checkClosed → checkClosed.match_1 → checkClosed._sparseCasesOn_1 → Nat.land → Nat.bitwise → … → Nat.bitwise_rec_lemma → Nat.div_lt_self → eq_false → propext`. Closed inequality has the analogous path. This is the previously recorded compiler helper issue, now verified against the current compiled environment.
2. `inferTraceProof/encodeTraceProof → …._mutual._proof_2 → add_pos_iff → not_and_or → Classical.propDecidable → Classical.choice`. The same generated termination proof reaches `Quot.sound` through `contravariant_flip_iff → funext`, and reaches `propext` through an order simplification theorem. Other generated termination proofs reach extensionality through Omega's integer-list lemmas.
3. `decodeTraceProof → …._mutual._proof_1 → Nat.unpair_right_le → Nat.pair_unpair → Nat.sqrt_le → …sqrt_isSqrt… → Classical.byContradiction → Classical.choice`. Omega and square-root correctness lemmas supply the other two paths. The `Nat.unpair` executable itself has an empty report.

These are causes in the implementation, before invoking native-section semantics or soundness. They are not demonstrations that finite checking mathematically needs choice or extensionality.

A checked bounded replacement is now available in this scratch directory:

- `OptionLeafCore.lean` imports only `Init`. Exhaustive unary `Option` splits implement the same equality/inequality leaf operations. All **9 owned declarations, including 5 theorems, have empty axiom sets**. The audit used only the temporary core directory and pinned Lean search path, rejecting Mathlib/Drk/Concise imports.
- `ConstructiveBridge.lean` reuses the **same existing** `Equation`, `AProof`, `NProof`, and `NFormula` types. It replaces only those leaf calls in otherwise identical complete arithmetic and quantified inference clauses. No formula constructor, proof rule, substitution parameter, or inferred conclusion is changed.
- `inferAProof_eq p` and `inferNProof_eq p` prove equality of the entire inferred `Option` result for **every** old proof tree. This preserves both rejection and the exact accepted conclusion, not merely truth of a smaller translated fragment. `accepted_exactly p φ` supplies the corresponding acceptance equivalence.
- The five executable roots `checkClosedConstructive`, `checkClosedNeConstructive`, `inferAProofConstructive`, `inferNProofConstructive`, and `checkNProofTreeConstructive` each have **empty axiom sets**. Their complete dependency graph excludes both original checker definitions and model meanings (`denoteA`, `ArithmeticHolds`, `numberFormula`, `NativeFormula`, `scalarSection`, `sectionProduct`). Existing closed evaluation and substitution remain required dependencies.
- The bridge file has 61 owned declarations: 56 have empty reports; its five compatibility theorems retain `propext` and, for the inference/acceptance bridges, `Quot.sound`. The latter comes from the proof route used to compare the existing implementations. No `Classical.choice` appears in this bridge audit. The bridge still imports the old Mathlib-dependent syntax module: **empty actual checker dependencies are not a claim that this whole file is Init-only**.

This is a genuine finite-checker improvement on the complete existing AProof/NProof syntax. It does not yet replace the seven-constructor TraceProof checker or any raw natural-code decoder. The new checker is not installed in the main solution.

The next precise split is feasible without changing the accepted language or numeric code representation:

1. Keep all current constructors and rule clauses. Package syntax, equality, substitution, evaluator, and the new exhaustive leaves in a pure syntax/checking layer; keep native section meanings in a separate bridge. Because the inherited Drk sources are frozen, a standalone core can use a constructor-by-constructor copy with proved inverse translations, or initially continue using the original types while proving empty actual dependencies. Suppress only unused generated injectivity lemmas when auditing every pure-module declaration, as already done in the existing constructive cores. Do not infer a foundation result merely from removing imports.
2. Replace the TraceProof/list mutual size recursion with the **existing actual nested recursors** `TraceProof.rec` and `TraceProof.rec_1`. Their signatures were checked and saved in `BridgeAudit.log`; fresh built-in reports also show empty axiom sets for both recursors, `lessAt`, `boundedAt`, and `substituteNFormula` (`recursor-helpers.json`). For inference use motive₁ `Option NFormula` and motive₂ `Nat → NFormula → Nat → Bool`: the list result takes the binder index, exact row, and starting numeral. For encoding use motive₁ and motive₂ `Nat`, retaining every tag and `Nat.pair` payload literally. Prove pointwise equality to `inferTraceProof`, `checkTraceChildren`, `encodeTraceProof`, and `encodeTraceChildren` for every existing object. This avoids the generated size-decrease proof terms rather than postulating termination or changing the rules.
3. Retain the actual tags, division/modulo, and executable `Nat.pair/unpair`. Define each numeric decoder structurally on fuel, then expose the wrapper with fuel `n+1`. In a recursive trace or child-list call the subcode is strictly below the parent. Lower syntax decoders need their **own** independently total wrappers: a zero-coded trace base may call a zero-coded lower proof, so one global fuel budget must not be decremented indiscriminately across the syntax layers. Prove `decodePure n = decodeOld n` for every natural code, including all rejected cases. Merely accepting sufficiently large fuel or proving only decode-after-encode would be too weak.
4. Construct a raw-code checker from the new decoders and structural trace inference, then prove Boolean equality to `checkTraceProofCode` for **both arbitrary numeric inputs**. Audit the new function independently, and separately reprove constructive soundness where needed. Preservation bridges necessarily mention the old constants and can retain their axioms; they must not be advertised as empty-axiom proofs of the unchanged old checker.

The numeric descent proof can initially use the old bound lemmas in the equivalence bridge while keeping the new executable function itself free of declared axioms. A fully independent constructive codec correctness proof would subsequently replace those particular square-root/pairing-bound and extensional proof paths. This distinction must remain visible.

Finally, `Concise/SolutionMembership.lean:22–25` explicitly mentions `checkTraceProofCode` in `ProofMember`. Its current dependency footprint therefore does not disappear because a separate equivalent checker exists. The solution-membership vocabulary, its soundness, and its geometric interpretation would need an explicit constructive counterpart and checked equivalence. The present accepted non-null-existence boundary does not erase those remaining logical, scalar, or metatheoretic dependencies. No main-source promotion, full-calculus completeness claim, or foundation-free claim is made by this checkpoint.
