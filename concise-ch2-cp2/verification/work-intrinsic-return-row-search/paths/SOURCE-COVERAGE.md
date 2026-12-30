# Which manuscript claims are covered by the replay?

The [formal datum](../prior/ReturnSingleInput.lean#L8) has a [two-way recovery proof](../fold/FoldClosure.lean#L74). How many statements in the two manuscripts have been matched to proofs of their original scope is a separate question. This inventory keeps the manuscript, historical Lean and current replay identifiers together. It makes **no automatic transfer of proof status**.

## The source inventory

| Item | Count | What was checked |
| --- | ---: | --- |
| Named assertions | 198 | Exact spans and hashes of 194 CDI and 4 FPL statements |
| Definitions | 107 | Their own spans, excluded from the assertion count |
| Unnumbered items | 390 | 301 CDI and 89 FPL entries, including interpretations and repetitions |
| Dashboard claims | 33 | Claim IDs and text on their source lines |
| Source issues | 7 | Domain and convention issues, including three separately audited corrections |

The [prior ledger](../../../provenance/compact-dual-source-ledger.json) enumerates named environments. Its review of prose and inline mathematics is selective. The 390 unnumbered entries therefore cannot certify exhaustive prose coverage. The [previous source audit](../../source-ledger-audit.json) credited 35 whole named assertions, 33 CDI and 2 FPL, and separately checked 136 component entries. The other 163 named assertions retained an open source mapping. The former audit reported all three usual Lean axioms on each of the 67 primary declaration references across the 35 whole mappings. Those dependencies belong to that earlier external formulation. The old ledger marks internal solution membership for each of the 35 as uncertified.

## How to trace a claim

1. Find its stable ID in [source-items.tsv](source-items.tsv). The integer key joins the reports. The last field locates the original record in the JSON ledger by a slash-separated path with zero-based indices.
2. Look up that key in [source-conditions.tsv](source-conditions.tsv). It lists 592 inherited and 44 explicit assumption occurrences on the unnumbered items. It also retains 129 assumptions, 30 external inputs and 102 source definition references from earlier named correspondences. Repetitions count separately. An empty list means no such metadata was supplied. A statement's own hypotheses still apply.
3. Inspect [source-links.tsv](source-links.tsv). It includes every structured declaration location, down to the nested field within the source record. Each row is a whole-claim reference, component, correction or other reference. The last category includes supporting facts, definitions and repeated citations. These 931 references concern 600 distinct names. The 37 correction references stay separate from the original claims. A dash in the prior axiom column means the reference carries no separate axiom finding in this index.
4. Join on the full declaration name in [history-coverage.tsv](history-coverage.tsv). For 450 of the 600 names a corresponding historical theorem entry exists. This report covers all 7,343 historical theorem IDs, including those outside the 600 source references. The [old signatures](../../work-intrinsic-return-row-orbit/historical.tsv) and [comparison classes](../../work-intrinsic-return-row-orbit/signature-check.tsv) are preserved. The replay column checks exact spelling and declaration kind. At the G09 checkpoint, 1,128 of the 7,343 names occur as theorems in the archived graph and 81 further names recur as theorems in the later replay. A matching name alone does not prove a type match. Binder counts refer to that replayed name, never to a proposed replacement.
5. For proposed replacements, split the final column on spaces and resolve each key in [source-suppliers.tsv](source-suppliers.tsv). It gives the fully qualified replay name, declaration kind, direct proposition inputs and reachability from four recording theorems. Reachability includes statement, proof and definition dependencies. It does not by itself establish the recorded content of an external statement.

## Which comparisons remain open?

The old inventory flags 2,435 comparisons. There are 2,280 historical statements with axioms in their types, 153 literal proposition equalities and two separate arithmetic proof-search questions. These are comparisons of earlier formulations. They are neither a count of independent mathematical assumptions nor prerequisites for invoking the current recovery theorem. The equality columns distinguish the indexed biconditional from the literal equality.

The [signed crosswalk](../signed/history.tsv) covers 155 historical names, including 94 analogues and ten partial matches. The additional G09 entries trace three signed Gram identities and one affine component. At the G09 checkpoint, six of the 35 earlier whole assertions have row analogues for every primary declaration. One more, the pair-invariance proposition at CDI line 3659, uses a partial match. The other 28 have no primary declaration linked here. The field `primary_names_with_candidates` reports this lookup, explicitly flagging any partial candidates. Other references and component proofs do not contribute to it. Missing candidates are leads for investigation, never disproofs.

For example, look up `CDI:signed-triangle-and-phase-calculus:theorem:signed-three-point-gram-identity` at CDI line 2730. The [identity](../fold/FoldGramIdentity.lean#L68) uses the recovered determinant, three pair readings, the cyclic product and its adjoint. [The real part](../fold/FoldGramAlgebra.lean#L79) is recovered by halving the trace. The [domain test](../fold/FoldGramRecord.lean#L42) requires the three nonzero diagonals. The [record](../fold/FoldGramRecord.lean#L60) takes only the named datum as a proposition premise. Its [affine clause](../fold/FoldGramRecord.lean#L34) describes each entry. None of these observations identifies the scalar carrier with the old external complex type. The old mappings and the mathematical candidates therefore have separate columns. Every new exact source status starts as `not-assessed`.

## Recheck

Run these commands in the parent search directory.

```sh
python3 -B paths/source_coverage.py
python3 -B paths/test_source_coverage.py
```

After an updated guarded fold replay, use `python3 -B paths/source_coverage.py --refresh` to regenerate only these reports. The [summary](source-coverage.json) contains input digests and actual replay counts. The checker reassembles the inputs of the saved receipt, checks the archive and new dependencies and validates declaration locations against the older mapped files. It reads historical references to Mathlib sources as text. It does not compile Lean, start Lake or import those sources into the proof. The [regression tests](test_source_coverage.py) include a deliberately matching theorem name, a partial whole claim, invalid source spans, unjustified transfer from repetitions and corrections, and deletion of the signed Gram proof dependencies.
