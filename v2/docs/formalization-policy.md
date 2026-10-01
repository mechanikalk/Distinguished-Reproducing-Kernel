# How papers enter the formal development

1. Freeze the source and record provenance before interpreting its claims.
2. Give claims stable paper IDs and exact section/theorem locators.
3. State definitions, hypotheses, conclusions, and dependencies separately.
4. Prove the smallest faithful statements; record an unavailable bridge as an
   open obligation rather than replacing it with an axiom or `sorry`.
5. Compare terminology, normalization, domains, and assumptions with admitted
   earlier papers. Classify differences before resolving them.
6. Extend the import graph only after reviewing that paper's dependencies.

Use `definition`, `proved-conditional`, `open`, `disputed-premise`,
`divergence`, and `interpretation` as distinct statuses. A proof conditional on
a supplied structure establishes an implication, not the existence of the
structure or its intended physical realization. Structure fields count as
assumptions and must appear in the claim map.

The active `Drk/` build begins from scratch. Historical `algebraic/formalization/`
files are not imported automatically. Any reused result gets an explicit
dependency review. Do not convert old status claims into v2 proof status.

For FPL, start from the complete DRK datum. C1–C7 are proposed necessary
consequences to derive from that datum, then apply together to identify its
possible realizations. They are not independently supplied selection
postulates. Dependencies and redundancy among them are permitted. In
particular, C5–C7 must be obtained together for the same realization: each is
necessary, without requiring logical independence. The proposed balance of
nonzero horizontal response with nonzero real phase response is a mechanism
to investigate, not an established construction. See the
[joint response target](../papers/no-free-parameters/joint-response-requirements.md).
The current `ClosureProposal` interface does not encode complete co-determination and must
not silently stand in for the full datum in selection or counterexample claims.

The September 22 kernel-defect shortcut retains that full conjunction. Evaluate
the defect with the same construction constrained by all prior requirements;
do not replace the selection problem by the last scalar-return equation.
Ordinary canonical reproduction with an independently supplied pairing is a
component calculation, not a candidate pass or evidence against joint selection.
The existing clauses can constrain one another; no independent choices of
normalization, response, metric or measure may be made to satisfy them separately.

The author's September 21 correction distinguishes nonzero produced-state
response from kernel drift. Do not require the whole state response, its
increments, or all its recursive variations to lie in a single scalar channel.
Do not require a future return to reject every state direction outside such a
channel. These are optional sufficient hypotheses of particular lemmas, not
necessary DRK clauses. C7 concerns the intrinsically identified boundary
response; absorption into Σ′ does not itself identify that response with a
line. Preserve additional state content and its renewed admission throughout
the calculation. See [the corrected proof](../papers/no-free-parameters/produced-response.md).

The author further clarifies that the metric and measure remain the same over
reproduction, after the construction's prescribed identifications. Require
this of the same joint realization; do not substitute a new measure, section
pairing or normalization to make a failed integral reproduce. Distinguish
metric volume from any realized weighted measure. If both are functions of the
same maintained K, preservation may be a consequence of exact kernel return,
not an independent selection postulate. The Hilbert-basis integral is an
auxiliary representation until linked to that maintained metric/measure.

The author restored C7 for the exhaustion-based selection theorem and clarified
that its derivation belongs to the same C5–C7 necessity problem. The latest
September 22 instruction is to derive C7 from the full conjunction. Direct
kernel-defect calculations are tools within that argument; they may also
exclude a candidate without requiring exhaustion or a count of response copies
as prior steps. See the [combined attempt](../papers/no-free-parameters/full-conjunction.md).
Keep C7 explicit in conditional theorems that use it and record where it is used;
do not insert it into a direct-exclusion argument that does not use it. Do not claim
that its derivation from DRK or C1–C6 has thereby been established. Do not add
`n = 2` or another unmarked selection premise. C5/C6's real absorber-line
requirements remain distinct from C7 and from the complex-line interpretation
needed in the dimension proof; retain that bridge as an explicit input.
Deriving incompatible
necessary requirements is sufficient to exclude a candidate; an explicit
failed operator is not additionally required. Existence of the surviving
realization and coverage of the classification still need their own proofs.

The later direct matrix route is not required to instantiate the abstract
`Requirements`, `NecessityTarget` or `C7FromFullConjunction` interfaces. These
are optional target bookkeeping. With the existing nonzero Euler quadratic,
the matrix dimension theorem uses horizontal covariance and determinant-one
flow for the same represented generator. It has no additional full-geometric-
response, state-orbit, derivative-transport or boundary-exhaustion premise.
Response retained in the produced state is a different statement from a
specified boundary response being exhausted by a generated line. Do not
substitute one for the other. Trace existing suppliers and identify aliases,
coordinate maps and derived values before treating a repeated parameter as
a new input. Preserve any actual signature input until its supplier is connected.

Keep imported manuscripts unchanged. Put corrections and proposed replacements
in the audit or a separately versioned revision. Run `make check` after changing
Lean or the intake; record actual results and remaining scope.
