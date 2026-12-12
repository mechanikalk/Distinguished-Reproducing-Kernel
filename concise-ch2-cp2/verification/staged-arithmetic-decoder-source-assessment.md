# Native numeric codec scope and next replacement

This is a read-only source assessment, coordinated with the constructive-checker agent. It does not implement a codec, run Lean, change a canonical source, or promote any source assertion. The next implementation is separately owned in `/private/tmp/CH2ConstructiveCodecs`.

## Smallest complete next checkpoint

Replace all four clauses of the term decoder, followed by the equation wrapper. Define structurally recursive `decodeATermFuel : Nat → Nat → Option ATerm`, exhausting to `none` at zero fuel and using the exact current tags and payloads at successor fuel. Define `decodeATerm n := decodeATermFuel (n + 1) n`. The required compatibility theorem is

```
∀ fuel n, n < fuel → decodeATermFuel fuel n = oldDecodeATerm n
```

and hence equality of the total wrapper for **every** `n : Nat`. Equation decoding then calls two independently total term wrappers on the two components of `Nat.unpair n`, with a second arbitrary-input equality theorem. Do not restrict to closed terms, proof-generated codes, successful parses, or a bounded sample. References are legal term syntax even though closed-evaluation proof leaves reject them.

Induction on fuel, generalizing `n`, proves adequacy: in tags 2 and 3 each unpaired component is at most `n / 4 < n`, so it is less than the predecessor fuel when `n < fuel + 1`. Keep the old unpair bounds and arithmetic reasoning in the external compatibility proof. The executable definition should depend on structural fuel recursion, the original finite syntax, and unchanged numerical `Nat.unpair`, not the old decoder or a well-founded decrease proof. Source: `ArithmeticCoding.lean:13–35,52–64`.

This completes one leaf-codec layer. It **does not yet reduce the currently defined `ProofMember` dependency closure**, because all original upper decoders and the raw checker still call the original implementations. That reduction requires subsequent replacement and actual wiring; a theorem of extensional equality alone does not rewrite existing constants.

## Exact code and acceptance domains

All paths below are relative to `Drk/Papers/Logicality/` unless stated otherwise.

| Layer | Exact occupied tags / payload contract | Owning source |
|---|---|---|
| Term | Modulo 4: literal, register reference, addition, multiplication; binary children are `unpair (n / 4)` | `ArithmeticCoding.lean:13–35` |
| Equation | Pair of complete term codes; no constructor tag | `ArithmeticCoding.lean:52–64` |
| Formula | Modulo 5: equality, conjunction, disjunction, negation, existential register binder; binder index and entire body retained | `FormulaCoding.lean:13–45` |
| Arithmetic proof | Modulo 8: reflexivity, closed computation, symmetry, transitivity, addition, multiplication, instantiation, additive commutativity | `ArithmeticProofChecking.lean:145–186` |
| Quantified proof | Modulo 7: arithmetic equality, closed inequality, conjunction, left/right disjunction, existential introduction, universal introduction | `QuantifiedProofChecking.lean:169–197` |
| Trace proof | Modulo 7: base quantified proof, closed not-less, conjunction, left/right disjunction, existential introduction, bounded rule | `TraceProofCoding.lean:15–64` |
| Trace children | Zero is empty; nonzero is `pair (head proof code) (tail list code) + 1` | `TraceProofCoding.lean:28–32,66–74` |

**Every raw natural number denotes syntax.** This is already proved, rather than an assumed well-formedness condition: term/equation encoder surjectivity at `CheckerClauses.lean:14–57`; arithmetic-proof surjectivity at `ProofCheckTrace.lean:317–369`; formula totality and exact decoder graph at `FormulaCoding.lean:74–132`; quantified-proof surjectivity at `QuantifiedProofChecking.lean:213–255`; mutual Trace/list surjectivity, totality, and exact graphs at `TraceProofCanonical.lean:14–105`. The residue fallback `none` is unreachable for the total decoders. A replacement must retain the exact `Option` result on all inputs, but should not invent a class of malformed raw tags. Fuel exhaustion may reject inside the auxiliary fuel function; the proved `n + 1` wrapper must never introduce that rejection.

The actual checker, `TraceProofCoding.lean:130–145`, decodes **both arbitrary natural inputs**, then accepts exactly when the decoded proof infers the decoded formula. Its exact `checkTraceProofCode_iff` has no closedness, supported-fragment, admission, generated-code, or truth premise. `TraceProofCanonical.lean:109–127` additionally exposes the exact numerical result function: zero means inference rejection; a positive result is the inferred formula code plus one. Its successor-result equivalence quantifies arbitrary proof/result codes. Zero as a *result sentinel* must not be confused with rejection of proof code zero.

## Rejections and distinctions that must survive

The main rejection cases are inference failures and wrong conclusions, not malformed numeric syntax. Preserve all existing constructors and syntactic tests:

- Arithmetic closed leaves reject an unevaluable side or unequal numerical values; transitivity rejects mismatching middle terms. Other recursive rules propagate child failure. Instantiation preserves exact register and replacement term (`ArithmeticProofChecking.lean:16–19,46–67`).
- Quantified closed-inequality leaves reject unevaluable or equal values; existential introduction requires exact equality to the numeral-substituted body. Universal introduction remains its existing negated-existential syntax, with no new restriction (`QuantifiedProofChecking.lean:100–114`).
- Trace closed-not-less requires both closed evaluations and `right ≤ left`, retaining the supplied order-binder index. The bounded rule requires a closed bound `B`, distinct indices `k ≠ i`, **exactly `B + 1` children**, and the exact substituted row at every index. It is not a truth evaluator or a checker of a truncated prefix (`BoundedProofChecking.lean:57–79`).
- Child-list compatibility must quantify every `i`, row, starting numeral, and list, not just the start-zero call used by the bounded rule. The existing exact list theorem is `BoundedProofChecking.lean:98–116`.
- Even a successfully inferred proof must reject a different requested formula code. Do not replace syntactic equality by semantic equivalence or alpha-renaming.

A separate property such as decoding one's own encodings, acceptance-preservation in one direction, or soundness of accepted inputs is insufficient to establish these exact behaviors.

## Dependency-preserving continuation

After the term/equation checkpoint, replace formula and arithmetic-proof decoders, then quantified-proof decoding, then the mutually recursive Trace/list decoders. Each layer must call independently total wrappers for **lower types**. The numerical code need not decrease across types: code zero passes Trace base → quantified equality proof → arithmetic reflexivity → literal zero. A single fuel counter decremented across every type transition would wrongly reject this legal input at wrapper fuel one.

Within a same-type decoder, or the mutually recursive Trace/list pair, decrement structural fuel for each recursive edge and prove the same `n < fuel` adequacy invariant. Trace recursive payloads are bounded by `n / 7 < n` when their non-base tags occur; nonempty-list components are at most `n - 1 < n`. Lower-type payloads receive their own wrappers. Preserve all nested pairing depths, in particular the bounded rule's indices, bound, row, and children.

Finally compose the new decoders with `Concise.ConstructiveTraceChecker.check` using nested exhaustive option cases, and prove

```
∀ proofCode formulaCode,
  newCheckTraceProofCode proofCode formulaCode =
  oldCheckTraceProofCode proofCode formulaCode
```

The existing numeric-result interface may also be reproduced and compared for every input, using the already proved exact successor-result equivalence. This is an optional equivalent interface, not permission to omit formula decoding inside proof payloads or to alter formula encodings. A structural replacement for the Trace encoder is separately feasible, but changing an encoder alone does not change the current raw-input checker.

Audit the executable definitions and their generated owned constants for empty declared-axiom closure and actual required/forbidden dependencies; audit universal bridge theorems separately. The existing agent audit reports `Nat.pair`/`Nat.unpair` executable closures empty, so changing those numerical algorithms is unnecessary. Their bound lemmas may remain in compatibility proofs with the reported standard axioms. An empty executable axiom list does not mean Init-only imports, no Nat/inductive substrate, an axiom-free equality bridge, or a foundation-free geometric model.

## Exact membership boundary

`Concise/SolutionMembership.lean:22–25` still defines membership as old numeric acceptance plus reproduction of the complete actual stored packet. `proofMember_iff` at 28–36 retains actual source admission, and `proofMember_sound` at 40–42 applies to every accepted certificate and valuation. Closedness and `traceSupported` appear only in the existence/completeness statements at 47–72. A later constructive membership bridge must retain the same state, valuation, raw proof code, formula, packet, and history; it must not impose that supported fragment on arbitrary accepted certificates.

Replacing executable codecs does not by itself replace the arithmetized checker graph, numerical trace representation theorems, raw `ProofMember`, or geometric semantic soundness. Those interfaces can inherit exact semantics via the universal equality proofs, but their own implementation and axiom-route changes require explicit follow-up. No such change is claimed by this assessment.
