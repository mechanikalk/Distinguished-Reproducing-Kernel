# Existing-calculus inverse certificates

`NativeInverseCertificates` constructs closed raw proofs of:

* every nonzero scalar has both inverse identities, `a * inv a = 1` and `inv a * a = 1`;
* if `a` is nonzero and `a * b = 1`, then `b = inv a`.

Only the existing scalar-reflection inference is used. Context guard indices identify the explicit nonzero antecedent; inverse uniqueness uses the checked ideal multiplier `inv a`. Both complete raw trees pass the unchanged combined Boolean checker. No positive-foundation inference is used and no nonzero assumption is silently removed.

`NativeInverseCodes` supplies exact old combined-calculus proof/formula codes and acceptance, plus tag-only embeddings using the already defined positive checker codec. The mapped trees are checked independently and still use only old rules. Every proof/formula code has its exact decoding theorem.

`NativeInverseConclusions` interprets both old accepted codes and their positive-code embeddings over the constructed Gaussian field via arbitrary-code soundness. Its exact meanings retain the nonzero guard. This establishes genuine inverse laws in the native proposition language, without claiming axiomatic freedom, full scalar-carrier selection, analytic completion, source admission, or an execution-datum membership result. Root's separate bridge handles membership.

All three modules have strict pinned `lean -o` builds. `InverseAxioms` records all owned declarations' builtin axiom closures and the imported module names. `summary.json` rehashes current sources, snapshots, artifacts, compiler and recorded direct imports. This is bounded evidence; it does not claim a fresh full physical import-forest or full type/body graph audit. The prior six-module positive package remains unchanged. Earlier conclusion/inventory build evidence remains as history; the final selected second builds include both old-code and positive-code corollaries.
