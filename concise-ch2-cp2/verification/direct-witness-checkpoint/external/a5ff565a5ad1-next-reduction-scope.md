# Witness and completeness reduction boundary

The current canonical membership predicate already checks the constructive raw
checker and decodes the actual stored numeral through the constructive decoder.
The current exported local graph has no old raw-checker path from ProofMember,
storedHolds or reproductiveHolds, and no canonical definition directly names the
old raw checker. The remaining old raw-checker references are compatibility
theorem interfaces and proofs. The exact current inventory is recorded separately;
this observation concerns the exported local type/body graph, not an import-level
independence claim.

The new private witness proofs recover every eight-tag AProof, seven-tag NProof,
seven-tag TraceProof and arbitrary zero/cons child list from exactly the existing
codes. Invalid inference objects are included. No binder-distinctness, child-count,
substitution-validity, truth or acceptance premise is used in decoding. The exact
Boolean check identity also preserves rejection. Ten direct proof declarations
now have empty axiom closures. The five current ConstructiveWitness public theorem
statements can remain unchanged: three direct inverse/check statements become
empty-axiom proofs, while accepted_encoded and legacy_accepts_encoded remain
explicit legacy compatibility interfaces because their types name old inference
or old raw checking. A separate accepted_encoded_structural relates the same raw
check to ConstructiveTraceChecker.infer without those legacy names.

The next membership bridge should add proofMember_constructive_iff with the same
source/state, valuation, code and formula as proofMember_iff, but the right-hand
check is ConstructiveCodecs.checkTraceProofCode. Its forward admission proof uses
the actual reproduction conjunct and executionDatum.admissible_iff_reproduces
plus traceCertificatePacket_admissible_iff. Its backward proof builds the same
stored numeral/formula witness from direct decodeNFormula_encode and
ConstructiveCertifiedSoundness.encoded_sound at the packet's exact shifted
valuation, using nativeFormula_prepare and the actual packet/view identities.
It should not call proofMember_legacy_iff, proofMember_checked,
reproductiveStoredFormulaHolds_checked_packet_iff or old numeric soundness.
The geometric/native semantic substrate remains; this is removal of old checker
proof routes, not a claim of empty axioms for the whole membership predicate.

supported_source_iff can keep its exact existing statement. Its positive direction
currently obtains an old-inference witness from traceSupported_complete and
passes through legacy_accepts_encoded and proofMember_iff. To remove this old
checker route, prove a separate structural completeness theorem with exactly the
same formulaRegisters=empty, traceSupported=true, valuation and truth hypotheses,
but conclude existence of p with ConstructiveTraceChecker.infer p=some formula.
Then use accepted_encoded_structural and proofMember_constructive_iff. The witness
code remains the same structural encoding; no code-format or admission change is
needed. Merely composing old completeness with infer_eq would not remove the old
inference dependency and must not be counted as that reduction.

There is a substantive remaining classical boundary in full recognized-fragment
completeness. BoundedProofChecking.number_boundedAt (lines30–43) expands the encoded
bounded universal as a negated existential of a negated row, then uses not_not to
obtain positive row truth. For arbitrary supported rows containing unbounded
existentials, this is not a simple constructive Boolean test. TraceFormulaDerivations
lines145–253 additionally uses classical finite witness choice and old inference.
Finite list witness assembly can be reproved by induction, but that alone does not
remove the double-negation step. A direct structural completeness proof can remove
old checker/decoder correctness dependencies while retaining the separately
measured classical semantic dependency. Do not promise full-fragment empty-axiom
completeness, silently require row decidability/stability, narrow the fragment, or
claim a total extracted proof-search algorithm.

The current general accepted-code geometry APIs can retain their old acceptance
hypotheses as compatibility wrappers. New own-check variants can feed actual
members directly, but old-check public statement types necessarily retain the
old executable's dependencies. No change to the original full language, raw
input domain, exact numeric codes, or geometric reproduction requirement is
needed for the witness inverse checkpoint.
