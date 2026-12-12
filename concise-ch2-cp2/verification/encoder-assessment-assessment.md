# Numeric encoder foundation assessment

The current `ProofMember` has **no remaining axiom dependency inside its numeric encoder components**. Its claimed-formula encoding reaches `encodeNFormula → encodeEquation → encodeATerm`, plus `Nat.pair`; all four freshly report `[]`. `Nat.unpair`, reached through the new decoder, also reports `[]`. Rewriting these already-empty functions would not reduce their declared-axiom dependencies.

The current membership definition was verified against the frozen private compiled artifact, not a live main-cache build. Its actual dependency closure contains the new raw checker and constructive stored predicate and excludes the old raw checker. Nine encoder/pairing roots and the membership root were independently checked with pinned Lean `collectAxioms`; the exact dependency graph agreed. The membership closure has 16,203 declarations.

| Constant | Reachable from `ProofMember` | Fresh axioms |
|---|---|---|
| `encodeATerm` | yes | `[]` |
| `encodeEquation` | yes | `[]` |
| `encodeNFormula` | yes | `[]` |
| `encodeAProof` | no | `[]` |
| `encodeNProof` | no | `[]` |
| `encodeTraceProof` | no | `propext`, `Classical.choice`, `Quot.sound` |
| `encodeTraceChildren` | no | `propext`, `Classical.choice`, `Quot.sound` |
| `pair` | yes | `[]` |
| `unpair` | yes | `[]` |

The distinction is visible in source. `Concise/SolutionMembership.lean:30–33` takes the proof code `q : Nat` as an input and encodes only `φ`. `Drk/Papers/Logicality/InternalRepresentation.lean:117–119` stores that supplied `qCode` unchanged through `formulaPacket`; `FormulaWitness.lean:19–23` encodes the formula. Neither `ProofMember` nor `traceCertificatePacket` reaches `encodeTraceProof`. The actual compiled graph separately confirms `supported_source_iff → encodeTraceProof`: `SolutionMembership.lean:84–86` constructs an encoded proof witness in its completeness direction. Source-only examples of other witness-code callers are `Concise/CubicCertificate.lean:80`, `ProductSolution.lean:32–33` and `CompatibleCertificate.lean:178`; no fresh axiom claim for those higher callers was inferred from a potentially stale upper artifact.

## The remaining encoder dependency

Only the two Trace/list encoders in this nine-root inventory have the standard three dependencies. Both pass through `encodeTraceProof._mutual._proof_2`, introduced by the size-based mutual termination route in `Drk/Papers/Logicality/TraceProofCoding.lean:15–32`:

- To `propext`: `_proof_2 → lt_add_iff_pos_left._simp_1 → propext`.
- To `Classical.choice`: `_proof_2 → add_pos_iff._simp_1 → add_pos_iff → not_and_or → Classical.propDecidable → Classical.choice`.
- To `Quot.sound`: `_proof_2 → contravariant_swap_add_of_contravariant_add → contravariant_flip_iff → funext → Quot.sound`.

`encoders.json` records complete shortest paths including each root. These are dependencies of the logical executable definitions, including erased termination proofs. This does **not** mean their runtime algorithm invokes classical choice.

## Smallest exact next replacement

Keep the existing native TraceProof type, all seven tag numbers, every nested payload, `Nat.pair`, and the already-empty lower encoders. Add only the mutually recursive TraceProof/list encoder pair with ordinary matches and explicit structural termination (`p => p`, `ps => ps`), as already demonstrated by the constructive tree checker. Avoid direct nested-recursor calls as executable definitions: the pinned compiler previously rejected that strategy even though the proof-level recursor worked.

The required contracts are unconditional equality with the old encoders for **every original TraceProof tree and every child list**, preserving codes exactly. The body must retain base7*, tags1–6, all bounded/exists payloads, empty-list0 and cons(pair(head,tail)+1). Audit both executable closures as `[]`, exclude old encoder aliases and semantic shortcuts, inspect all private/generated declarations, and run all-constructor/list code-generation probes. Compatibility proofs may initially retain old implementation axioms. No new implementation was created in this assessment.

After that pair is checked, explicitly change applicable witness-code constructors to call it and prove exact code equality at each changed interface. Merely adding an unused equivalent encoder does not reduce any existing caller's dependency. The existing membership predicate need not change because it accepts an already supplied Nat code. Exact numeral equality must retain packet contents, certificate identity, history and all existing acceptance contracts.

## Remaining semantic boundary

The full membership definition still reports `propext`, `Classical.choice`, `Quot.sound`. Its fresh shortest paths go through `ConstructiveStoredFormula.reproductiveHolds → storedHolds` and existing complex/function-space infrastructure:

- `instCommCStarAlgebraComplex → Complex.instCompleteSpace → CompleteSpace.prod → propext`;
- `Complex.instNormedAddCommGroup → Complex.norm_add_le' → Real.linearOrder → Classical.propDecidable → Classical.choice`;
- `Pi.addCommMonoid → Pi.addMonoid → Pi.addMonoid._proof_1 → funext → Quot.sound`.

These are concrete dependency examples, not claims that those axioms are logically indispensable to every geometric model. None can be removed merely by replacing an encoder already reporting `[]`. Imports still include Mathlib; Nat, inductive data, recursion and Lean's kernel remain foundational. The proposed Trace encoder change targets witness construction only, not NativeFormula, actual reproduction, geometric soundness or elimination of metatheory.

Independent read-only review by source_mapping confirmed the predicate-versus-witness distinction and the requirement for all-tree/all-list encoder equality. Only files in `/private/tmp/CH2EncoderAssessment` were written. No source, canonical module, main cache, original copy, document or ledger was changed.
