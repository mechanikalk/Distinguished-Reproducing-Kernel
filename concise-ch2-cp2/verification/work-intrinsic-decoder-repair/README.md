# Repairing the historical numerical decoders

[Decoder.lean](Decoder.lean) proves **all 32 decrease obligations** for the original numerical decoders. They cover arithmetic terms, arithmetic proofs, quantified formulas, quantified proofs and the mutually recursive trace and child-list decoders. The declarations keep their original names, types and universe parameters. Each new proof also passes an independent `#print axioms` check before kernel replay.

These replacements clear the type dependencies of all 39 statements identified in the previous type graph. **Eighteen now have proofs under their original names**. The [index](decoder-index.md) links the proofs, the 21 remaining statement probes and the 18 supporting replacements reused from the earlier audit.

## What was proved

For any natural input, both coordinates of its unpairing are bounded by that input. The proof uses the integer square-root inequality and subtraction bounds. A nonzero tag makes the parent positive. Division by the tag base strictly decreases a positive parent, and each subsequent coordinate projection preserves that strict bound. The two child-list calls instead use the positive parent's predecessor.

Nine restored theorems compare actual implementations. The four structural decoders for terms, arithmetic proofs, quantified formulas and quantified proofs agree with the corresponding inherited decoders for every input and every adequate fuel budget. Their four total wrappers choose sufficient fuel automatically. Decoding an equation agrees as well. Each proof compares two finite recursion budgets by induction, using the exact step function of the historical well-founded decoder. The result is equality of the complete option value, including rejection.

The other nine theorems concern the cubic expansion, products, powers, projections, projectors and incidence. Their historical statements contain acceptance hypotheses. The fixed certificates and polynomial identities prove their conclusions independently, so the proofs leave those hypotheses unused. This does not establish soundness of arbitrary accepted codes.

The remaining 21 types are checked as propositions only. The trace and child-list **termination** proofs are complete. Their arbitrary-input **agreement** theorems and the general legacy proof-checking claims remain open in this supplement.

## Audit scope

The [kernel report](decoder-audit.json) records the 39 original signatures and paths through the checked constants. Every retained computational definition uses its original body. The 68 theorem replacements comprise 32 strict decreases, 18 historical implications or equalities and 18 reused supporting proofs. The 176 checked roots include those replacements, 83 source theorems, four step functions and 21 statement probes. Each probe is a definition of type `Prop` whose value is the exact historical statement, with the original theorem absent.

The direct dependency union has 1,315 declarations including 426 proofs. The [265 external terms](decoder-external.md) include Drk, Mathlib and Batteries declarations. This supplement elaborates against the original libraries. After elaboration, a fresh Lean kernel with no imports and trust level zero checked 6,028 declarations, including 3,944 proofs with recording support, and generated 111 further recursors. It rejected a corrupted proof and checked all three kinds of proof recording. The [log](decoder-replay.log) gives the scopes. Counts overlap the earlier replays.

## Rechecking

From the containing package run `python3 -B decoder/check_decoder.py` for an offline consistency check of the graph selection, [replay input](decoder-input.txt), signatures, dependencies, root inventories and membership evidence. The checker reads the pinned `../LocalReturn.zip` and `../types/types-graph.gz` relative to its own directory. In a standalone copy those two inputs may instead sit beside the scripts. Run `python3 -B check_decoder.py` from that directory.

For a fresh Lean 4.29.1 check, use `python3 -B replay_decoder.py` from the script directory in the original workspace. This requires the earlier pinned builds. The optional `--save` flag regenerates the local replay evidence.
