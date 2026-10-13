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

The author's October 6 admission clarification fixes the intended membership
criterion: Sigma carries the selected K and realizes its symmetries throughout
the carried geometry. Content may transform or be exchanged under those
symmetries; every field need not be pointwise fixed. Admission is not an
independent filter that can discard a symmetry-compatible test state after
its actual return fails. The current generic `AdmittedDomain.admitted` API
permits an arbitrary predicate, so its one-way carriage/symmetry theorems do
not yet express this intended equivalence. Well-defined action, predecessors
and forward reproduction certify a solution on the symmetry-defined domain;
they are not additional hidden membership tests. Keep exact carriage of the
selected representative: equality of abstract symmetry groups alone does not
identify the kernel or its normalization. A fixed-input stabilizer and its
allowed-presentation transport must still be calculated on the whole packet.
Nonzero section-fiber phase motion must not be substituted for a nonzero
produced tangent-direction response without proving their connection.

The author's October 4 clarification is to solve the datum as one simultaneous
recursive fixed point. Kernel, generated action, admitted states and renewed
return constrain the same closed loop; the argument has no distinguished
starting event or prescribed order in which those objects must be obtained.
The dimension and the form of the return R are solution quantities of those
joint constraints. Treat intermediate return formulas as partial calculations
within that problem, and distinguish the order of Lean lemmas from an asserted
order of mathematical generation. Completing the formal loop requires proving
its simultaneous constraints, without introducing a separate initial-event
requirement or declaring the current partial interface to be the whole datum.

The subsequent October 4 clarification requires one return spanning the whole
admitted configuration. Do not regenerate a different physical operator from
each piece of content. Carried local frames, tangent matrices, homogeneous
transport, and section lifts must represent the same action; changing source
and successor frames can change its coordinate matrix. Transport every part
with the common action, including the data that regenerates it on the next
cycle. The independently reseeded pair trial is a diagnostic of a rejected
construction, not a substitute for this shared return. This clarification does
not assert that the entire abstract state map is complex-linear or that the
full section representation has the tangent carrier's two-term quadratic.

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

The October 3 full audit adds a different direct route: a computed single
tangent commutator, trace balance and the existing nonzero quadratic imply
the dimension bound without horizontal covariance or C7. The two-vector
image bound is calculated, not postulated. Identify this commutator with the
same represented actual generator before applying it to DRK. Lie-algebra
membership or a sum of commutators is not that identity. A computed actual
determinant multiplier gives determinant one directly from exact kernel
return; the multiplier formula itself must be proved for that construction.
Dense higher-dimensional matrix diagnostics test reduced hypotheses only;
they are not full DRK counterexamples. Preserve this scope distinction in
both positive selection claims and negative examples.

The subsequent intrinsic-return connection strengthens that algebraic route:
the nonzero scalar quadratic of `A + trace(A) I` already forces `A` nonsingular.
For a single pair block, its computed two-vector image therefore gives
dimension at most two without trace balance or determinant preservation.
The constructor now uses the ambient dimension m directly (Fin m, degree m+1).
The reduced algebraic conditions alone permit dimension one. Exact dimension
two follows after connecting the same-generator trace-zero exclusion and a
unit anchor, or an independent defining pair; the historical range-restricted
endpoints retain an explicit 2 ≤ m hypothesis. Proper carriage alone is not
silently identified with any of these geometric lower-bound suppliers. The quadratic can pass through
an injective real-linear intertwiner of the same operator, without an abstract
algebra representation or exhaustion of the whole RKHS. This intertwining
identity must be calculated for the actual intrinsic carrier. The common Euler
volume defect can also be tested through the Hermitian Gram determinant, so
that test does not require identifying K with an oriented complex volume.

The subsequent kernel-jet construction derives an injective real-linear
carrier map from the explicit compact/noncompact kernel and proves its
geometric transport and differentiated intertwining. These calculated
geometric identities are no longer supplied hypotheses. Raw determinant-line
characters and their trace derivatives are retained; their cancellation is
proved only for the induced Hom from the base line, not used to normalize K.
The construction-specific dimension endpoint asks for the quadratic only on
all of these first jets. It does not identify the geometric generator with
the whole-state DRK generator or establish that DRK chooses one bracket.
Do not apply a contact-line quadratic to the complete tangent carrier without
checking its domain. Equally, do not impose a one-frequency quadratic on the
entire section space: the calculated unweighted geometric lift fixes the
origin section and has degree-dependent weights. Preserve existing abstract
scalar theorems while auditing which concrete response space realizes H.

For scalar-field selection, distinguish the generated algebra R[Q], its
commutant, and the full operator algebra. `GeneratedScalarCommutant` identifies
the first two on a faithful response exhausted by a single generated orbit.
It identifies the full candidate scalar algebra only when every scalar
commutes with Q. `GeneratedScalarFlow` can derive that commutation from
calculated same-input presentation identities followed by differentiation of
the actual readout. Covariance between different input states is not the
same-input identity. Existing two-vector tangent-carrier exhaustion is not
single-orbit real exhaustion; even the implemented CH2 seed has an original
scalar iI commuting with Q but outside R[Q]. A field-classification claim must
connect the relevant faithful scalar action and generated response, rather
than treating a complex subalgebra as exclusion of every larger geometry.

For an associative division algebra D, `GeneratedScalarDivision` removes
commutation and faithfulness as separate premises: a nonzero vector permits
scalar cancellation. It still requires Q to belong to D itself and the
response to be exhausted by R[Q]u. Do not substitute a matrix generator on a
D-module or a two-vector span over another field for these identifications.

The original-paper boundary-line alternative uses a real invariant subspace,
not necessarily a fixed vector. `VerticalRotationObstruction` supplies the
zero/one/three/seven-dimensional representation test; geometric application
still identifies the same primitive response with the second boundary layer
and supplies its rotations as symmetries fixing the complete generating input.
The real boundary is abelian, so its zero second layer is not a zero center.
The Riesz scalar-response bridge is sufficient and requires exact invariance
of the scalar functional. Actual C2 phase-direction covariance does not by
itself supply a field-neutral primitive boundary response or a nontrivial
complete-input stabilizer.

The backwards reconstruction now derives the carrier quadratic from local
exact kernel return of a specified nontrivial real two-term map `aI+bQ`.
The same first-jet return formula identifies that map by injectivity. Do not
continue listing the quadratic or metric identity as separate assumptions
of this new endpoint. Its explicit construction hypothesis is that the
actual return has this common form with the calculated single-bracket Q.
An exact exponential flow is not sufficient to supply it: the checked
off-diagonal CH3 bracket has an exact exponential kernel symmetry while its
two-term quarter return has a defect. This remains a diagnostic of the
intermediate implication, not a full DRK counterexample. No new datum axiom
or unconditional selection claim is introduced by working backwards.

The full intrinsic generator remains `Q=A+trace(A)I`, with
`A=u vᴴ-v uᴴ`. Backwards recovery must retain that trace contribution:
`A=Q-trace(Q)/(n+1) I`. The Hermitian and skew parts calculated from a
specified return R are not independent operators. Within a verified real
two-term formula they recover the same Q up to its fixed real coefficient;
one endpoint alone does not identify an unspecified flow generator.
Trace reduction is an invertible algebraic calculation, not a proof that
the reduced block factors as a single pair. The scalar geometric phase
supplier is kept as support and is not substituted for the full intrinsic
generator. If trace balance is derived downstream of the nonzero quadratic
and dimension theorem, label it as a result of that specified return,
without claiming that the actual DRK return formula has thereby been proved.

The subsequent direct-contradiction review takes the full recursive datum as
the premise throughout. Do not ask its outputs to prove that premise again.
Reconstructing a finite two-term return is optional: a contradiction between
one required actual event and one higher-dimensional obstruction suffices.
The first-jet quadratic route already bypasses finite-return reconstruction,
covariance, determinant preservation and C7, provided its quadratic is derived
on that same carrier. The new direct jet residual is a quadratic residual,
not yet an actual returned-kernel defect. Exact recursive return proves local
constancy of every fixed kernel readout along an eventually admitted family,
without regularity of the family or successor. Calculate the proposed
residual's connection to that same event; neither moving kernel evaluation
arguments nor geometric section-label variation alone supplies an admitted
whole-state variation. These are scope checks on the calculation, not new
clauses to add to the datum.

The author's subsequent local/global clarification allows different local
regions or content components of a successor to display different parts of
the kernel symmetry. Global symmetries may exchange those regions; neither
each region nor its content must be fixed by every symmetry. Preserve the
distinction between the carried kernel geometry and the evolving whole state.
For a line-valued kernel, retain the prescribed chart and fiber transport when
expressing exactness; do not reinterpret a freely chosen scalar normalization
as transport. Local redistribution of content does not by itself weaken the
existing one-event exact-return clause. The proposed finite-return variant
remains under discussion and has not replaced the core datum.
