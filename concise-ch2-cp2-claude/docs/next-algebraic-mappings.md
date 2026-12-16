# Next algebraic source mappings

This audit concerns only this independent `concise-ch2-cp2` copy. The five initial target groups below supply seven named source assertions; the three diagonal-packet statements now bring CDI coverage to ten. Preserved Drk/formalization files remain unchanged. A located theorem or written adapter is not a completed source proof until its compilation and axiom audit are recorded. Arithmetic solution membership remains a separate obligation.

## Conventions that affect the mapping

CDI means `algebraic/compact-dual-invariants/tex/main.tex`. Its affine pairing is first-slot-linear, `Bε(u,v)=1+ε(u₁ conjugate(v₁)+u₂ conjugate(v₂))` (256–283). The new `Concise/HermitianCycles.lean` defines the actual homogeneous signed form `diag(1,ε,ε)`, restricts it to `(1,u)`, and proves that this is exactly CDI's affine denominator. This avoids treating the affine denominator itself as a sesquilinear form on affine coordinates.

Two conventions in `algebraic/formalization/Stage1RawHermitianAlgebra.lean` require explicit correction:

- `RawHermitianForm.tripleProduct` (73–74) is **minus** the unsigned cyclic product. CDI's `Omega` is the unsigned product divided by all three diagonals. Stage 1's `tau` (77–78), or `Drk.FPL.KernelTriplePhase.normalizedTriple` (36–37), has the appropriate sign.
- Stage 1's `crossRatio(a,b,c,d)` (81–90) is `h(c,a)h(d,b)/(h(d,a)h(c,b))`. CDI uses `h(a,c)h(b,d)/(h(a,d)h(b,c))`. The exact Stage 1 adapter is `crossRatio(c,d,a,b)`, with a commuted denominator. Using the same ordered quadruple silently conjugates the CDI invariant.

For arbitrary antiunitaries, affine chart representatives may need renormalization. Their homogeneous action does preserve the conjugated signed pairing; an affine action may instead preserve it with nonzero endpoint weights. The new module works on actual homogeneous representatives and separately identifies affine invariants. It does not assert that every antiunitary preserves the chosen affine chart or fixes its first coordinate.

## 1. Signed three-point Gram identity

ID: `CDI:signed-triangle-and-phase-calculus:theorem:signed-three-point-gram-identity`, CDI **2730–2745**. Definitions: signed triangle data 2696–2719 and normalized determinant 2721–2728.

The complete conclusion has both the `Omega+conjugate(Omega)` and `2 Re(Omega)` forms. Its normalization denominator is the product of the three nonzero diagonal terms; the determinant itself is allowed to vanish under the preceding explicit definitions. Off-diagonal nonvanishing is not needed for this identity.

Located supplier:

`Drk.UniversalHermitianClosureGeometryCH2.RawHermitianForm.gramDet3Expanded_eq_pair_tau`, `algebraic/formalization/Stage1RawHermitianAlgebra.lean:281`.

It proves the unnormalized expanded determinant equals the diagonal product minus the three diagonal-weighted pair numerators plus `tau+star(tau)`. The form assumptions are explicit scalar action and Hermitian laws (32–39). This is genuine algebraic content, not a Stage target tag.

**Whole-statement adapter:** `Concise.GramTriangle.signed_three_point_gram_identity` supplies both clauses. Its Gram matrix uses the actual `Matrix.det`, expanded by `Matrix.det_fin_three` (`Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean:815`); its pair terms have the required norm-square numerators. It divides using only the three nonzero diagonals and derives the real-part reformulation through `Complex.add_conj`. No determinant-nonzero or off-diagonal-nonzero hypothesis is added. Separate affine identifications cover the Gram matrix, pair modulus and determinant normalization.

## 2. Projective cancellation

ID: `CDI:compact-dual-cross-ratios:proposition:projective-cancellation`, CDI **3575–3587**. The inherited domain is the nonzero denominator in 3564–3573; each of the four representative scalars is nonzero. A zero numerator is allowed.

Located supplier:

`Drk.UniversalHermitianClosureGeometryCH2.RawHermitianForm.crossRatio_smul_of_scale_ne_zero`, `algebraic/formalization/Stage1RawHermitianAlgebra.lean:373`. The representative wrapper at 562–645 preserves a nonzero-denominator domain. Reorder endpoint pairs as described above.

New unrestricted adapter: `Concise.HermitianCycles.projective_cancellation_entries` proves the scalar-entry cancellation without a dimension or signature restriction. `projective_cancellation` derives the exact signed-carrier specialization with CDI's cross-ratio ordering, source denominator domain and all four nonzero scalar premises. The factorizations now come from `ProductSolution`'s internally accepted factor-count certificates through checker soundness, followed by explicit field cancellation. `crossRatio_affine` identifies the displayed quotient with CDI's affine formula.

The neighboring CDI statement “Cross-ratio compatibility under diagonal equivalence” (3614–3625) is now proved by `DiagonalPackets.cross_ratio_compatibility` for arbitrary diagonally related complex matrices, including preservation of the nonzero denominator domain. Its proof uses the same internally certified factor route.

## 3. Diagonal projective descent

ID: `CDI:signed-closed-kernel-cycles:proposition:diagonal-projective-descent`, CDI **2902–2916**. The inherited definition (2844–2865) uses every `m≥2`, cyclic indices, nonzero diagonals **and** nonzero adjacent pairings. Each representative scale is nonzero.

Located partial supplier:

`Drk.FPL.KernelTriplePhase.normalized_weighted_transport`, `Drk/Papers/NoFreeParameters/KernelTriplePhase.lean:71`, proves exactly normalized three-point transport for arbitrary nonzero endpoint weights. `triple_weighted_transport` at 49 supplies the unnormalized norm-square factor.

New signed-carrier component: `Concise.HermitianCycles.normalized_triangle_rescaling` proves the three-point normalized identity with independent representative scalars. It preserves the triangle's nonzero-diagonal domain; unlike the closed-cycle definition, the triangle definition permits zero off-diagonal pairings. Restriction to the closed-cycle domain gives the `m=3` instance.

**New whole-statement adapter:** `Concise.ClosedCycles.diagonal_projective_descent`, in `Concise/ClosedCycles.lean`, now proves descent for all `m≥2`. It uses `finRotate m` as the cyclic successor and derives cancellation from a finite-permutation reindexing proof. `ClosedCycleDomain` retains every nonzero diagonal and adjacent pairing; `closedCycle_rescaled_domain` proves that scaling preserves that domain. `closedCycle_affine` identifies the exact source `Bε` product. The new module passed the full build and axiom audit; see the verification section below.

## 4. Triangle phase reversal

ID: `CDI:antiunitary-phase-reversal:corollary:triangle-phase-reversal`, CDI **3750–3763**. Source antiunitary definition: 3640–3657. The full conclusion is the conjugation identity and the unordered orbit `{Omega,conjugate(Omega)}`.

Located faithful algebraic supplier:

`Drk.FPL.KernelTriplePhase.normalized_conjugating_transport`, `Drk/Papers/NoFreeParameters/KernelTriplePhase.lean:88`. Its normalized triple has exactly the unsigned numerator and all three diagonal factors. Set the endpoint weight to one when acting on homogeneous representatives. The supplier requires no extra geometric assumptions; its totalized extension to zero diagonals does not erase the manuscript domain in the source adapter.

New signed-carrier adapters: `Concise.HermitianCycles.triangle_phase_reversal` and `triangle_phase_orbit_range`. The input is a conjugate-linear bijection preserving the conjugated **actual signed form**, with all three source diagonals nonzero. `antiunitary_triangle_domain` proves that the transformed triple remains in that domain. The range theorem proves that every simultaneous iterate has one of the two displayed values and that iterates zero and one realize both; domain preservation holds at every iterate. `coordinateConjugation` constructs such an antiunitary explicitly on each sign. `omega_affine` identifies the invariant with the source's affine formula.

The orbit is a set with at most two values; it has one element when `Omega` is real. The source's phrase “two-point orbit” must not be translated into a false cardinality-two assertion without a nonrealness hypothesis.

The preceding whole statement “Closed cycles are conjugated” (3705–3721) now has `Concise.ClosedCycles.closed_cycles_conjugated` for arbitrary `m≥2` and `closed_cycle_phase_reversal` for the argument-modulo-`2π` clause. Both retain the entire source domain. The phase statement uses `Real.Angle` and `Complex.arg_conj_coe_angle`, `Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean:399`. A raw equality `arg(conj z)=-arg z` is false on the negative real axis with the principal argument convention. The same new module supplies both clauses of “First cycle cases” (2867–2876) through `first_cycle_pair` and `first_cycle_triangle`.

## 5. Cross-ratios are conjugated

ID: `CDI:antiunitary-phase-reversal:proposition:cross-ratios-are-conjugated`, CDI **3772–3781**. Keep the nonzero denominator and source endpoint ordering; numerator nonvanishing is unnecessary.

New signed-carrier adapter: `Concise.HermitianCycles.crossRatios_conjugated`. It substitutes the antiunitary law into all four entries and applies conjugation to multiplication and division. `antiunitary_crossRatio_domain` proves preservation of the exact nonzero-denominator domain. This is a direct source-facing proof; no preexisting whole antiunitary cross-ratio supplier was located.

Stage 1's `crossRatio_pair_swap_eq_star` (430–437) concerns exchanging the two endpoint pairs. It is not an antiunitary transport theorem and should not be used as a nominal substitute without constructing the missing transformation correspondence.

## Verification and solution-membership boundary

The full `make check` build, signature and axiom audit passed for HermitianCycles, ClosedCycles, GramTriangle and DiagonalPackets. All ten CDI named source correspondences are now promoted in the source ledger with exact source/report hashes and axiom reports. The full audit includes every module-owned declaration, including private/generated constants. The geometric statements' whole-formula internal membership remains separate from the newly checked factor component.

`Concise.SolutionMembership.supported_solution_iff` (62–72) applies to a closed supported arithmetic `NFormula`; `ProofMember` (22–25) requires an accepted checker certificate. It does not accept an arbitrary Lean proposition or proof. These algebraic adapters therefore still need a faithful encoding and recognized certificate if the intended completion criterion is literal arithmetic solution membership. `Concise.MemberGeometry` explicitly retains that boundary (5–8).

## Next exact source targets

The first three queued targets are complete: cross-ratio compatibility
(3614–3625), diagonal cyclic-phase invariance (2809–2821), and cyclic-phase
compatibility (6298–6306). `DiagonalPackets` derives the positive norm-square
multiplier and the nonzero phase domains without projecting an assumed
stable-packet phase field. The following construction targets now have written
proofs in the expanded entry; their current full-audit evidence is recorded in
the source ledger.

1. **Pair invariants are fixed**, CDI 3659–3671: `QuadranceSpread` proves
   antiunitary invariance of diagonals, reverse-pair products and pair modulus,
   then arbitrary expressions and finite determinants whose inputs are exactly
   those atoms. The full second clause is included.
2. **Cross-pole convention correction**, CDI 4494–4505 and dependencies:
   `CrossPole` proves the corrected orientation and uniqueness, a counterexample
   to the original statement, and corrected mixed/covariance formulas with
   conjugated determinant factors. The source erratum remains distinct from
   proof of the original assertion.
3. **Operator recovery and foundational provenance**: `GeometricNegation`
   uses actual events; `ProjectiveArithmetic` constructs framed incidence
   arithmetic; `CompatibleLogic` constructs the compatible-subspace logical
   context; `QuadranceSpread` derives invariants from projection. Recovery
   inside the existing complex model leaves its arithmetic foundation open.

The archived drafts are superseded by their integrated modules.
`ProjectiveInterpretation` lifts actual incidence operations to projective
classes, proves all finite polynomial-interpretation laws, and interprets the
product certificates there. `SignedCarrier` separates the base signed pairing
from `HermitianCycles`, allowing `ProductSolution` to consume this geometric
interpretation without an import cycle. Its generic formula bridge uses the
formula obtained from an arbitrary accepted code; it does not substitute the
two fixed factor certificates for that soundness argument.

`LogicTransport` derives the compatible context and atom truth readouts from
an actual admitted state and proves their transport by its actual event. This
does not yet encode these geometric claims in the internal proof language.
Its successor-frame result supplies a component of FPL `prop:return`; the
module alone does not discharge another whole manuscript assertion.

`ProjectiveReciprocal` and both quotient interpretations include literal
incidence division with intrinsic nonzero denominator domains. `ProductSolution`
uses its cancellation theorem. `GeometricNormalization` constructs projection
coefficients, quadrance and spread in the actual admitted frame.

`CarriedTransport` now supplies the literal quotient event map, transported
assignments and projection inputs. `StoredFactorTransport` identifies canonical
assignments with actual scalar-origin valuation-register readouts. The integrated
`IncidenceCertificateCore` has an Init-only empty-axiom audit; its exact finite
coefficient formulas supply addition and multiplication coordinates through
`IncidenceCoordinates`. Shared construction data and the light complex
interpretation avoid the previous import cycle while preserving public APIs.

`IncidenceSolution` stores the coefficient conjunction in a native proof packet.
Its generic coordinate/member/history theorems recover formula truth from any
accepted inherited code, then use the generic carried construction. They do not
assume an inherited proof decodes to a core proof or substitute fixed acceptance.
The concrete existence/history endpoint separately supplies computed acceptance,
exact original orbit identity, original valuation entries and valid carried
outputs. The internally coded claims remain finite coefficients; complex/module
laws, geometric validity and calibration remain in the external semantics.

`ArbitraryHermitianGeometry` extends the exterior/polar correspondence to every
nondegenerate three-dimensional complex Hermitian carrier. It derives Gram
invertibility, constructs the actual exterior form and projective pole maps,
proves basis/volume/spanning-pair independence, and supplies quotient modulus
and projection incidence/uniqueness. The complete source correspondence for
CDI4447 passed the full umbrella, axiom and source-ledger audits. The nondegeneracy
premise is explicit, as required by the source's Hermitian-dual identification.

`TrianglePhase` supplies legal equal-pair-data examples with distinct nonzero
cyclic products, actual angle classes modulo 2π, and distinct determinants on
both faces. Pair data determine the magnitude, and phase completes the cyclic
invariant and determinant. The stronger every-fixed-fiber reading of CDI2772
is false: a legal independent compact triangle has pair packet (0,1/4,1/4),
and its whole non-null fiber has determinant 1/2. The whole source row remains
open with scoped proved components and an explicit wording issue. No complete
unitary orbit-classification theorem is inferred.

Remaining work includes separate compatibility with the independently stated
Riemannian/radial metrics, faithful internal encodings for the complete geometric
assertions, derivation of the scalar/module/calibration substrate, and uniqueness
for the intended datum beyond the specified signed comparison family. The local
projection-distance corollary CDI4189–4210 and both pair-metric readouts
CDI300–310 now have complete checked correspondences. Continue against the
complete source ledger; these results do not reduce its 198-assertion scope or
the user's foundational objective.

The following successors now pass the full main audit; historical staging
sources retain their original hashes:

- `IncidenceNegSubCore` and `IncidenceNegSubCoordinates` certify the literal
  negation/subtraction trees. The 16-declaration core has empty axiom sets.
  `SignedIncidenceSolution` puts all four arithmetic coefficient claims in one
  packet and proves actual register-section identities along its exact history.
- `CompatibleCertificate` encodes finite compatible-frame meet/join equalities
  using native proof trees. Arbitrary accepted codes entail actual geometric
  equality in their own packet; generated codes are accepted iff the finite
  expressions are equal. Both distributivities, exact history and event
  covariance are proved. This is a finite certificate schema, with no native
  subspace sort or universal theorem over arbitrary projective subspaces.
- `CompactProjectionOptimality` proves the compact overlap maximum on actual
  projective rays and their actual polar line, including a nonempty maximizing
  domain when the projection is zero. The locally normalized metric identification is supplied below.
  The source uses different compact distance scales at 301–309 and 8440;
  manuscript-wide reconciliation and tensor/path-length comparison remain open.

The reciprocal/division and projection coefficient successors are now
integrated and pass the full main audit. `ReciprocalConstruction` separates
syntax/validity from `IncidenceReciprocalCoordinates`; existing reciprocal
coordinate proofs consume the certificates. `FieldIncidenceSolution` combines
all six arithmetic claims in one actual packet with exact history and guarded
finite semantics. `ProjectionCoefficientSemantics` sits below
`GeometricNormalization`; `ProjectionSolution` supplies membership, history and
actual event covariance above the carried layer. Their finite certificates do
not internally encode the whole geometric propositions.

`CompactAngularDistance`, `CompactAngularTopology` and `CompactDistance` also
pass the combined audit. The local CDI4189–4210 corollary is now fully mapped:
an actual compact projective metric, its independently defined natural quotient
topology, attained unit-phase minimum, actual polar-line metric infimum and
sine-square spread formula, plus the signed residual and Gram-norm clauses.
The undoubled local normalization is explicit. See
`verification/integration-compact-distance-source-scope.md`.

`PowerCertificateCore`, `PowerCertificateSemantics` and
`PowerCertificateSolution` now pass the combined audit. Each external natural
exponent chooses a finite unit-and-product certificate; generic accepted codes
entail actual nested incidence, valid carried output, stored sections and exact
packet history. Nat induction and complex/module semantics remain external.

The positive-cone, arcosh, geometric-triangle, positive-ray-metric,
coordinate-estimate and topology chain is also integrated. `HyperbolicTopology`
proves the global ball-chart homeomorphism and equality of the independently
defined positive-vector quotient, ambient projective-subspace and actual metric
topologies. `SignedMetricReadout.metric_readout` supplies all of CDI300–310 using
the original full complex signed-denominator quotients, exact legal ball/all
compact affine domains, factor-two noncompact distance and undoubled compact
distance. See `verification/integration-signed-metric-source-scope.md`.

The separate equality with the independently printed Riemannian tensor or
doubled compact radial metric remains open. The whole metric theorem has no
internal proof-member certificate; field/module/analytic foundations remain.
Historical sources and direct-check evidence remain in `staging/` and
`verification/staged-*.json`; pending counts are recorded by the current staging
index rather than inferred from this historical list.


The actual and arbitrary-carrier projector modules and general finite closed-cycle
trace module now pass the combined main audit. CDI3089–3104,3141–3161 and
3195–3219 have complete checked correspondences. The proofs use actual linear
endomorphisms, intrinsic traces and literal reversed operator products; the
affine cycle endpoint retains its original domain. Whole internal certificates
for these geometric statements remain open.

The constructive Option, arithmetic/quantified-tree and Trace-tree checkers are
also integrated, with eleven executable roots having empty axiom lists and
nine universal equivalence routes. The next foundation step is exact numeric
decoding for every input, including rejection, followed by the unchanged raw-code
acceptance interface. Each syntax layer needs its own adequate fuel: code zero
can traverse several distinct syntax types without decreasing numerically.
Existing `ProofMember` still uses the inherited raw-code checker.

The next integration has eight frozen, independently checked staging sources:
four numeric decoder modules, one complete commutator-spread module, and three
projector-certificate modules. Their exact sources and audit manifests are in
`verification/staged-drafts.json`; none contributes to the current main counts.
The decoder family already preserves every numeric input through quantified
proofs. Continue with mutual Trace/list decoding, then prove Boolean equality
of the numeric checker for arbitrary proof and formula codes before changing
the checker component of actual membership. Keep the same packet, valuation,
proof code and history; do not restrict arbitrary accepted certificates to the
supported fragment used by existence theorems.

The projector certificate encodes the four-factor word permutation needed in
each matrix-product summand. Arbitrary accepted code and same-packet membership
entail actual rank-one multiplication and guarded idempotence without the old
multiplication identities. Stored vectors are actual Nat-valued register and
section-origin reads; the full matrix and Hermitian semantics remain external.
Before routing the existing main projector proofs through this certificate,
extract `Operator`, `dualRow`, `rankOne`, `projector` and `dualRow_dot` into a
light data module while retaining their `Concise.TraceProjectors` names. The
certificate semantics can then import those data without importing the theorem
module it will supply. The upper solution layer stays above both. The exact
plan is preserved in `verification/staged-projector-certificate-integration-plan.json`.

The commutator draft covers all four clauses of CDI3264–3290 on the exact
nonnull domains, including literal signed matrices and the interior-ball
specialization. Its source row remains open until canonical integration and
the full main/source audits pass. It supplies no internal whole-theorem code.

The subsequent combined audit integrates complete arbitrary-Nat decoders and raw
checking, and changes actual membership/stored decoding to those implementations
with unconditional equivalences. It also integrates the finite projector-factor
certificate and maps the full commutator/spread assertion CDI3264–3290. Earlier
checkpoint paragraphs above are historical. The remaining foundation work
at that checkpoint included Trace/list witness encoders. The current remaining work
includes reduction of legacy compatibility, the axioms of direct supported completeness, and scalar/module foundations;
whole geometric internal syntax and certificates are still open.

The next scoped source assessment is preserved in
`verification/next-source-assessment-assessment.md`. The earliest subsequent
Hamiltonian proposition (CDI3361–3366) needs differential-form infrastructure
and reconciliation of the normalized-lift sign in its printed proof: the
normalization has h(n,n)=ε, while CDI3405 omits that factor in the ratio. This
is now an integrated scalar correction and counterexample in
`Concise/HamiltonianNormalization.lean`; it is not a refutation of the whole
Hamiltonian proposition or a promoted source theorem. The independent three-clause projector/centered/coadjoint
covariance proposition at CDI3410–3423 is now integrated and fully mapped.

The complete structural Trace/list encoder draft is separately checked and
preserved at `staging/TraceEncoder.lean`: 19 owned declarations, 11 theorems,
17 empty axiom sets, two empty-axiom executable roots and exact old-code
equalities for every tree/list. Its canonical successor and actual witness
callers now pass the combined audit, with ten empty-axiom code generators.
All 116 historical staging records have integrated successors. These implementation
changes do not encode the entire geometric source language internally.

`HamiltonianNormalization` is included in the full audit. It proves the
signed-normalization scalar correction and refutes only the printed
missing-sign equality at CDI3403–3405 using a legal noncompact normalized lift.
The whole Hamiltonian proposition remains open with no promoted components.
This is recorded as separate corrected evidence, not transferred to the
original assertion's proof status.

`ConstructiveSoundness` now proves soundness for the complete unchanged
arithmetic/formula/Trace proof language and arbitrary raw code pairs. All 19
owned theorem declarations have empty axiom sets. Acceptance entails truth
of the actual decoded formula at every Nat valuation; no semantic premise,
closedness restriction or narrowed syntax was added.

`ConstructiveFormulaRoundtrip` now has 60 owned declarations (58 theorems),
all with empty declared-axiom closures. The full term/equation/formula inverse
retains arbitrary binders and exactly the existing encodings and decoders.
All 20 previous public statement types and universes are preserved; proof
bodies are replaced, and historical proof-body evidence remains separately pinned.
The unchanged `ConstructiveCertifiedSoundness.encoded_sound` now also has an
empty axiom closure. Its legacy-checker adapter retains the three audited axioms.

`ConstructiveWitness` now proves full AProof, NProof, TraceProof and arbitrary
child-list encoding inverses directly, including invalid inference trees.
Ten of its twelve owned declarations have empty axiom closures. The two
preserved legacy interfaces retain the three audited axioms because their
types still mention the inherited inference/checker. All five previous public
statement types and universes and all computational code values are preserved.
Structural acceptance is a separate empty-axiom interface, without an added
truth, closedness, binder-distinctness or accepted-proof premise.

The twelve semantic consumer routes continue to use the direct soundness
chain, including actual `ProofMember` soundness. `SolutionMembership` now uses
the direct structural admission and completeness bridges described below; its
original public types and membership definition are preserved. The earlier
436-type preservation result remains historical evidence. The numeric audit
still checks five soundness, seven inverse, two interface and twelve consumer
routes, alongside ten direct witness routes. Lean/Nat, Mathlib-using imports,
axioms retained by semantic completeness, geometric semantics and whole internal
geometric certification remain separate.

All 116 historical staging records have integrated successors; drafts are never
counted as additional main declarations. Current replacement evidence is in
`verification/integration-empty-formula-inverse.json` and
`verification/integration-direct-witness.json`. Prior formula, witness and
consumer manifests retain their original proof claims with explicit successor
or dependency-refresh notes; they do not claim unchanged replacement bodies.

`AffineStabilizerMoment` maps the complete two-clause affine stabilizer moment
readout at CDI3462–3481: the actual block-operator moment ratio and its central
radial specialization. It uses the first-linear frame pairing, actual L2 norm,
projective moment/trace and explicit nonnull guards; physical-chart guards are
derived where needed. The local signed-form convention is reconciled with the
later homogeneous form. This adds one whole source correspondence and two
components, without assuming the Hamiltonian identity. Internal certification
of the whole assertion and elimination of scalar/module foundations remain open.

`RadialMoment` maps the complete three-clause radial moment corollary at
CDI3510–3529. The actual central projective moment is expressed using the
Euclidean feature radius, the doubled compact angular distance and the actual
noncompact distance. Constructed isometric radial curves establish the sine
and hyperbolic-sine readouts, with the exact open-ball domain and zero included.
The doubled compact scale is explicit; it is not silently identified with the
undoubled local-distance convention. The earlier radial/log-kernel assertions
are now supplied by `RadialLogReadouts` below. Independent Riemannian
tensor/path-length comparison, the Hamiltonian identity and whole-geometric
internal certification remain open. Evidence for the moment statement is in
`verification/integration-radial-moment.json`.

`ConstructiveCompleteness` now constructs accepted structural Trace proof trees
for exactly the inherited closed recognized fragment, from its existing truth
hypothesis. All seven supported cases, arbitrary bounded rows and binder guards
are retained; finite child lists are built by induction. This is a semantic
completeness metatheorem, not total proof search or completeness for all formulas.
Its ten owned theorems have measured axiom sets: two empty, five using `propext`
and `Quot.sound`, and three using the standard three axioms.

`SolutionMembership` now derives source admission and the exact stored formula
packet directly from its constructive raw checker. The original `ProofMember`
definition and all fourteen previous owned declaration types and universes are
preserved. Arbitrary accepted codes retain the same source, valuation, formula,
reproduction requirement and full history. Supported-fragment existence uses the
direct completeness theorem and constructive encoder. Seventeen separate routes
check this construction and the retained compatibility/history interfaces. The
module has eighteen owned declarations: seventeen retain the standard three
axioms and the generated valuation matcher has an empty axiom set. No claim of
axiom-free completeness, whole geometry or elimination of Lean/Nat is made.

Current evidence is preserved in
`verification/integration-structural-completeness.json` and
`verification/integration-structural-membership.json`. Previous manifests retain
their original proof-body claims with explicit current-successor links.

`RadialLogReadouts` proves the complete radial contrast pair (CDI1255–1268)
and radial geodesic readouts (CDI1280–1299) from the actual cubic/inverse-cubic
kernel and its positive diagonal square-root normalization. The two signed
contrast formulas and two logarithmic radius formulas are counted as four
components; the existing rho-coordinate identities and actual isometric radial
curves supply supporting evidence. Compact affine points and the exact
noncompact open ball include the origin; nonzero radial overlap is proved.
The compact radial distance is explicitly doubled relative to CDI300–310.
These two whole assertions have no whole-formula internal certificate.

The whole all-pairs assertion CDI1220–1233 remains open. `KernelModulus` now
proves both non-log formulas on the full physical domains, including compact
zero overlap. `LogarithmDomain` proves the exact ordinary-log domain, and the
logarithmic equality is proved with that guard, automatic on the noncompact
Ball. This is a separate domain clarification; totalized `Real.log 0` is not
used to refute or silently discharge the source wording. The
independently printed Riemannian tensor/path-length identification, whole
Hamiltonian identity, scalar/module foundations and internal geometric
certification remain separate. See
`verification/integration-radial-log-readouts.json` and
`verification/integration-radial-log-source-scope.md`.

The finite-list helper `ConstructiveCompleteness.children_from_derivations`
now has an empty axiom set. It retains arbitrary start/count and the same
existential child derivations. All ten old owned types, universes and kinds and
nine other proof bodies are preserved. This reduces one helper from `propext`
and `Quot.sound` to no axioms; it does not make full semantic completeness
axiom-free. Its exact successor evidence is
`verification/integration-empty-completeness-children.json`. Older manifests
retain their historical proof and axiom claims with append-only successor links.

`FrameCompletion` proves projective output invariance for the literal addition,
negation, subtraction, multiplication and externally Nat-indexed finite-power
recipes. It retains a supplied complex-linear equivalence fixing each vector
on the number line, the same line inputs, and validity of every incidence node.
The output incidence follows from the actual final meet. Existence of an
identification between arbitrary completions, field reconstruction, Hermitian
isometry and hyperbolic-ball closure are not asserted. The complex field/module
and projective-incidence foundations remain; this is not a whole internal
geometric certificate. Evidence is in
`verification/integration-frame-completion.json`.

`KernelModulus.source_modulus_pair` supplies exactly the two non-logarithmic
formulas in CDI 1223 and 1225. `LogarithmDomain` and the guarded logarithmic theorem
provide separate domain-clarification evidence for CDI1229–1231: on physical
faces both log arguments are positive exactly when the off-diagonal signed
pairing is nonzero; the noncompact Ball supplies that condition automatically.
The physical compact pair `(1,0),(-1,0)` has zero overlap. This is not a refutation
of an equality using totalized `Real.log 0`, and no unstated extended-real
logarithm convention is supplied. The whole assertion remains open with two
proved components and no internal certificate. Current source totals are
35 whole assertions, 136 component records and three separately checked
correction records. Evidence is preserved in
`verification/integration-kernel-modulus.json` and
`verification/integration-kernel-modulus-source-scope.md`.

`ConstructiveScope` supplies list-based free-register data and the exact inherited
Trace-fragment recognizer. All 35 owned core declarations have empty axiom sets;
the seven executable definitions include the original accepted and rejected
syntax shapes and binder capture guards. `ConstructiveScopeBridge` proves
unconditional agreement with the existing Finset/recognizer interfaces and
retains their measured axiom dependencies. At that checkpoint the completeness and solution-membership proofs were
unchanged. The current completeness proof route is described below; the raw-code
checker and proof language remain unchanged. This
is not an additional Mathlib-free foundation module, all-language completeness,
or removal of bounded semantic double negation. Evidence is in
`verification/integration-constructive-scope.json`.

`FrameCompletionExtension` constructs the previously supplied identification
for the explicit transverse vector-calibrated families `O,X,r,O+X+r` and
`O,X,t,O+X+t`, with `r₂ ≠ 0` and `t₂ ≠ 0`. Its map fixes every number-line vector
and sends `r` to `t`. Literal addition, negation, subtraction, multiplication
and external Nat-indexed finite-power recipes retain validity of every node;
their outputs agree projectively. The general `FrameCompletion` theorem still
retains its supplied-map premise. The current projective-unit calibration
extension below removes that premise within its stated scope. Hermitian
isometry, ball closure and elimination of complex field/module foundations
remain separate. Evidence is in
`verification/integration-frame-completion-extension.json`.

`BisectorDescent.projective_descent` proves the complete signed bisector descent
assertion CDI3995–3998, with one source-clause component. The literal signed
Hermitian polynomial acquires the proved positive common factor under three
independent nonzero representative scales. Its zero locus is an actual set of
projective rays depending only on both focus rays and the test ray. The original
nonnull focus domain is retained; test points need only be nonzero, so isotropic
test rays and zero off-diagonal pairings remain allowed. Equal-pair-modulus
characterization and unitary covariance are proved separately below; metric
interpretation remains a separate assertion. Whole internal `ProofMember` certification remains not-certified.
Evidence and exact scope are in `verification/integration-bisector-descent.json`
and `verification/integration-bisector-descent-source-scope.md`.

The current source checker validates 35 whole named assertions, 136 component
records and three separately checked corrections. The unqualified all-pairs
ordinary-log assertion remains open with its two non-log components; its domain
clarification is not a refutation of totalized `Real.log`. All 116 historical
staging records have integrated successors; their raw bytes remain preserved.

`ProjectiveFrameCalibration` derives representative normalization and a linear
comparison map from projective incidence with the fixed unit point. The
auxiliary representatives `Y,S` and `Y′,S′` may be independently scaled. Their
nonzero joins must contain the fixed unit `I`, and both auxiliary points must
be transverse to the fixed number line. No comparison map or vector-sum fourth
representative is supplied. Literal addition, negation, subtraction,
multiplication and external Nat-indexed powers retain recursive validity at
every construction node and have projectively equal outputs. Fixed `O,X,I`,
complex division, modules and the scalar interpretation remain. This advances
O08 without promoting an additional manuscript assertion.

`ConstructiveScopeCompleteness` proves completeness directly using the
constructed list-based closedness and recognized-fragment predicates. The new
statement has an empty declared-axiom dependency closure; its full proof retains
`Classical.choice`, `Quot.sound` and `propext`. The measured Choice routes include
bounded-row semantic double negation and a separate `Nat.instTransOrd`
implementation path. The exact original seven cases and arbitrary supported
bounded rows, including unbounded existential rows, remain in scope. Truth is
still a metatheorem premise; no total proof search or all-language completeness
is claimed.

`ConstructiveScopeLegacy` proves exact all-input equivalence with the inherited
scope interface. The existing `ConstructiveCompleteness.traceSupported_complete`
keeps its original statement but now calls the new direct proof through that
compatibility theorem. Actual solution-membership consumers therefore use the
new proof. The compatibility statement still mentions inherited Finset scope
and retains its measured dependencies; it is not an empty-axiom theorem. The
previous helper proofs and all other declarations in that module are preserved.

`BisectorReadouts.polynomial_zero_iff_pairEta` proves the complete equal-pair-
modulus assertion CDI3966–3975, retaining nonnull foci and exactly the stated
nonnull test self-pairing. Equal quadrance and equal point-line spread follow
from the already constructed projection readouts, with actual projective
membership as a further consequence. They are derived quantities, with no new
primitive quadrance or spread law.

`BisectorReadouts.bisector_pairing_preserving_image`, in
`PairingPreservingMaps`, proves the complete covariance assertion CDI4023–4030.
Its input is an arbitrary carrier function preserving all signed Hermitian
pairings. A constructed linear recovery map and finite-dimensional algebra
derive linearity and bijectivity; the induced actual projective map then carries
the bisector set onto the bisector of the image foci. Both inclusions are proved,
and isotropic test rays remain allowed. Neither complete assertion has an
internally accepted geometric `ProofMember` certificate. Complex field/module,
finite-dimensional and projective-quotient foundations remain.

The current source ledger records 35 complete named assertions
(33 CDI and 2 FPL), 136 proved clause components and three
separately checked source corrections. Of the 194 CDI asserted environments,
161 remain open; two of the four FPL asserted environments remain open. All
116 historical drafts have audited integrated successors. Earlier proof artifacts
and source claims remain preserved, with the completeness proof replacement
recorded explicitly in the current audit links. The broader foundational goal
remains active.

## Historical 112-source incidence-validity checkpoint

At the preserved 112-source checkpoint, the checked development contained 112 Lean sources,
2,862 public theorem reports and 4,270
module-owned declarations (3,069 theorems). All 95
historical drafts have audited integrated successors; 40 integration manifests
link to the same fresh audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.

For the exact typed join/meet syntax, a nonzero final cross-product result
implies nonzero inputs recursively, including all atom leaves. The existing
checked output-coefficient formulas therefore prove full recursive construction
validity. The actual addition, negation, subtraction, multiplication, reciprocal,
division and finite-power consumer/member/history proofs use this bridge. Five
proof bodies in four existing modules changed; all 253 surviving declarations
in the eight affected modules retain their exact types, universes, kinds and
axiom sets, and the other 248 normalized bodies are preserved. One unused
generated proof helper was retired after checking that it had no incoming
compiled references.

Reciprocal remains projectively valid at zero. Raw projective division is valid
exactly when its two inputs are not simultaneously zero; the existing finite
division consumer still requires a nonzero denominator. No statement, packet
formula, certificate code or scalar domain was weakened. The per-node certificate
prototype remains separately preserved and is not imported.

At that checkpoint, the two power-data interfaces `checked_pointPower` and `power_member_data`
still reached the four older arithmetic-validity theorems through their type and
Number machinery. Their exact dependency paths remain recorded. Removing those
paths requires a lower-layer validity import split and replacement of the
underlying arithmetic suppliers; global removal is not claimed here.

Coefficient-formula solution membership supplies these geometric conclusions
through the existing complex interpretation. Geometric `Valid` is not itself
claimed as a newly encoded internal solution member. Scalar/module foundations,
Nat recursion, Mathlib and the measured standard three Lean axioms remain. The
original 1,830-file snapshot is still reported literally, with metadata drift
separated from strict verification of all 1,823 nonmetadata originals and all
461 copied Drk files. This work did not edit the original development or any
expected snapshot hash.

## Historical 119-source kernel-pairing checkpoint

At the preserved 119-source checkpoint, the checked development contained 119 Lean sources,
2,925 public theorem reports and 4,339
module-owned declarations (3,132 theorems). All 105
historical drafts have audited integrated successors; 41 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections;
all 695 source-record statuses are preserved.

The incidence-validity bridge now has an eleven-declaration lower base and a
five-declaration reciprocal/division facade. Ten public names retain their
statements while changing module ownership. One private helper is renamed and
re-elaborated; its proof body is explicitly not claimed to be identical. Its
generic caller changes the helper reference. Six public arithmetic/carried
proof bodies now use the existing checked coefficient certificates. Compiled
preservation covers 2,367 declarations in the 58 affected module names, with
these stated exceptions. The two preserved power-data interfaces
`checked_pointPower` and `power_member_data` now avoid the six old recipe-validity
suppliers in their complete type/body dependency paths. Fixed coefficient
certificates and the existing scalar and Number foundations remain.

For either face, an arbitrary complex sesquilinear form compatible with the
cubic kernel on the physical ball is exactly `c • signedForm`, where `c^3 = 1`.
Hermitian symmetry is derived for the anchor-normalized representative, which
is uniquely the signed form. Raw pairings retain the scalar phase ambiguity.
The proof uses the nonzero local cubic branch near the anchor and opposite
small affine scales; it does not assume Hermitian symmetry of the raw form or
use projector, quadrance or spread formulas to recover that form.

Actual projectors and retained/discarded norm ratios are independent of this
phase, giving the existing quadrance and spread readouts. Projection uniqueness
keeps the nonnull-pole premise. Totalized ratio equalities do not remove the
nonnull domains needed for geometric normalization. The noncompact kernel
premise is restricted to the actual physical ball; the same ball subset is
sufficient on the compact face.

Accepted cubic coefficient proofs and bare solution members supply these
external geometric consequences through the existing interpretation. This is
not a new internal encoding or solution-membership proof of every geometric
proposition, nor a proof of unrestricted completeness or primitive fixed-point
uniqueness. The compact arbitrary-history bridge has its separately reported
inherited kernel-section supplier; it is not included in the core supplier-absence
claim. Complex scalars, modules, sesquilinearity, chart/ball/kernel semantics,
exponentiation, real topology, Mathlib and the measured Lean axioms remain.

Original proof packages and the sixteen-owner predecessor remain frozen
historical evidence. The original 1,830-file snapshot is reported literally,
including metadata drift, with all 1,823 nonmetadata originals and all 461
copied Drk files independently rechecked. This work did not edit the original
development or any expected snapshot hash.

## Historical 130-source native-geometry checkpoint

At the preserved 130-source checkpoint, the checked development contained 130 Lean sources,
3,335 public theorem reports and 5,192
module-owned declarations (3,629 theorems). All 116
historical drafts have audited integrated successors; 42 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged; this integration adds no
newly mapped whole manuscript assertion.

One full geometric formula is now internally encoded, checked, stored and
proved to reproduce: quadrance plus point-line spread equals one, with both
nonnull self-pairing guards and all six complex coordinate quantifiers. The
same formula schema covers both compact and noncompact signs. It contains
the actual signed pairing, conjugation, inverse, retained projection and
discarded vector expressions. The checker recomputes their guarded algebra;
its input contains complete syntax rather than a geometric theorem name or
an arithmetic sentence asserting checker acceptance.

Term, formula and proof numeral encodings have unconditional decode/encode
roundtrips and injectivity. Raw checking decodes both exact inputs before
checking the formula. The three Init-based core/codec modules have empty
builtin and independently memoized axiom sets, including their generated
declarations. The fresh isolated foundation audit now covers
14 modules and 1,041
declarations (387 theorems), all with empty axiom
sets. This is a dependency result inside the trusted Lean kernel.

The existing execution datum carries the actual formula and proof numeral
sections together with every original source section and every arbitrary
complex valuation register. Native quantifiers range over all actual scalar
sections, and equality compares the interpreted sections. On arbitrary states,
variable interpretation uses their scalar part; the prepared packet registers
and bound values are actual scalar sections. This does not identify arbitrary
non-scalar sections merely from their origin values. Acceptance supplies truth
through a uniform semantics proof; truth is not inserted as a packet data field.
The same admission, successor, events and four-return history retain the whole
packet. The corresponding geometric statement and carried comparison retain
the original nonnull domains. The separately reported carried packet output
and history routes retain the original kernel-section synthesis supplier as
part of their inherited state context. These diagnostics enforce its exact
presence and do not describe those context paths as supplier-free.

The inherited numeral language and earlier coefficient-certificate interfaces
remain intact. Full internal membership of other geometric claims, including
the complete kernel pairing classification, remains open. Complex scalars,
field/star/module structure, chart and kernel semantics, Mathlib and the
measured foundations of the interpretation remain. This checkpoint does not
prove unrestricted completeness, eliminate the scalar substrate, or prove
primitive fixed-point uniqueness. The finite-sample phase successor and
nondegeneracy experiments are not integrated here.

All 4,339 previously owned declarations retain their compiled statements,
bodies, ownership and axiom sets; no prior mathematical module source is
changed. Historical proof packages, stages and claims remain preserved. The
original 1,830-file snapshot is reported literally, including metadata drift;
all 1,823 nonmetadata originals and all 461 copied Drk files are independently
rechecked. This work did not edit the original development or any expected
snapshot hash.

## Historical 140-source defining-companion checkpoint

At the preserved 140-source checkpoint, the checked development contained 140 Lean sources,
3,480 public theorem reports and 5,519
module-owned declarations (3,790 theorems). All 126
historical drafts have audited integrated successors; 43 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged; this integration adds no
newly mapped whole manuscript assertion.

The complete defining companion proposition is now an encoded generic
unique-pair problem. For every complex determinant value and every unit vector
in complex dimension two, there exists exactly one orthogonal companion with
that determinant. The problem contains the universal parameters, unit premise,
existential pair, both output equations and uniqueness. No nonzero coordinate
or determinant restriction has been added; a zero determinant is allowed.
This is companion uniqueness for each parameter choice, not uniqueness of the
primitive realization, initial state or mathematical universe.

The executable rule checks explicit polynomial linear combinations of equality
premises with exact coefficient-list lengths. A uniform soundness proof derives
existence from the supplied witnesses and uniqueness from the supplied ideal
identities. Problem and certificate numeral encodings have unconditional exact
decode/encode laws and injectivity for arbitrary indices and lists. Raw checking
decodes both complete objects before running the generic checker; malformed or
extra payloads are rejected. No theorem-name opcode or assumed target truth is
used. The four new core/codec modules have empty builtin and independently
memoized axiom sets, including generated declarations. The fresh isolated
foundation audit now covers 18 modules and
1,215 declarations (430
theorems), all with empty axiom sets inside the trusted Lean kernel.

The existing execution datum carries the actual problem and certificate
numeral sections, every original source section and all arbitrary complex
valuation registers. Native universal and unique-existence quantifiers range
over actual scalar sections, with exact assignment and section equality.
Acceptance supplies truth through generic semantics. The same admission,
successor and events preserve the packet through its complete history and
four-return cycle. Arbitrary accepted-code soundness does not call the fixed
companion certificate; the dedicated existence endpoint does supply that
certificate. Inherited state-context dependency paths remain explicitly
reported, rather than being claimed absent from the scalar substrate.

The earlier native quadrance/spread schema remains intact. This new complete
companion clause is progress toward the full reproductive Specification; its
kernel, phase, direction and arbitrary section-expansion clauses remain
separate work. Primitive realization coverage and the intended larger
uniqueness theorem also remain open. Complex scalars, field/star/module laws,
section semantics, Mathlib and the measured logical foundations of the
interpretation remain. This does not establish an axiom-free foundation for
all mathematics or derive Lean's checking rules from the datum.

All 5,192 previously owned declarations retain their compiled statements,
bodies, ownership and axiom sets; no old mathematical module source is changed.
Historical proof packages, stages and claims remain preserved. The original
1,830-file snapshot is reported literally, including metadata drift; all 1,823
nonmetadata originals and all 461 copied Drk files are independently rechecked.
This work did not edit the original development or any expected snapshot hash.

## Historical 155-source whole-kernel return checkpoint

At the preserved 155-source checkpoint, the checked development contained 155 Lean sources,
3,673 public theorem reports and 5,926
module-owned declarations (4,014 theorems). All 141
historical drafts have audited integrated successors; 44 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged. These native problem schemas
add no newly mapped whole manuscript assertion. The audit contains
1,032 selected route records: the
67
distinct new selected roots comprise 35
ordinary routes and 32 context diagnostics;
the ordinary routes also appear in the construction audit. The
409 per-declaration policy gates,
including 2 shared old equations,
are accounted for separately rather than counted as additional selected roots.

Two complete conditional kernel-return problems now have encoded generic
proofs, exact scalar and native-section meanings, and reproductive membership.
The first states equality of the entire signed two-point degree-three kernel
under an arbitrary unitary two-by-two matrix. The second states the same whole
kernel return for the actual carried tangent generator, including its trace
term, from unit-direction and unit-phase premises. Both compact and noncompact
faces are covered. The inverse is the existing total complex inverse, including
its value at zero; this does not assert analytic continuation through poles.

The generic equality calculus checks explicit premise lookup, guarded ideal
consequences, reflexivity, symmetry, transitivity and operation congruence.
Its problem syntax records parameters, guards, all equality premises and the
conclusion. Complete problem/proof numeral decoders reject malformed or trailing
payloads, with unconditional exact encode/decode and injectivity laws. No
acceptance proxy, theorem-name opcode or assumed target-truth field is used.
The six new core/codec modules have empty builtin and independently memoized
axiom sets. The fresh isolated foundation audit now covers
24 modules and 1,407
declarations (471 theorems), all with empty axiom
sets inside the trusted Lean kernel.

The existing execution datum carries both numeral sections, every original
source section and arbitrary complex valuation registers. Native quantifiers
range over actual scalar sections. Generic accepted-code soundness derives the
encoded proposition without a fixed target certificate. Dedicated construction
endpoints supply the explicit certificates. The source-frame endpoint extracts
kernel carriage and both unit conditions directly from the actual reproduction
witness before applying arbitrary-code soundness. Exact events, whole history
and the four-return cycle preserve the same packet.

Inherited scalar/basis support and source admission/history dependencies remain
explicit context diagnostics with exact TYPE/BODY paths. They are not claimed
absent from the carrier foundation. Arbitrary-code entailments exclude fixed
certificates and the old substantive frame, unitarity and kernel-return laws.
The earlier quadrance/spread and unique-companion members remain intact.

The implemented reproductive Specification already has an external definition
and external existence/unique-output proofs. Its remaining internalization
includes the clause for every indexed section and every finite expansion,
followed by one native Specification sharing the same companion and output
across all clauses. Input kernel, unit-phase and unit-direction foundations,
primitive-realization coverage/selection/uniqueness, and scalar/logical/section
foundations remain open. This does not derive all mathematics or Lean's own
checking rules from the datum.

All 5,519 previously owned declarations retain their compiled statements,
bodies, ownership and axiom sets; only the umbrella import list changes among
old sources. Historical proof packages and claims remain preserved. Unchanged prefix rules
add exactly two newly visible generated equations to 257 old exclusion fields;
all prior exclusions, required suppliers and dependency counts are preserved.
The exact 930 previous route records remain frozen as historical evidence. The raw
1,830-file original snapshot remains reported literally, including metadata
drift; all 1,823 nonmetadata originals and all 461 copied Drk files are rechecked.
This work did not edit the original development or any expected snapshot hash.

## Native finite expansions and external Specification assembly

The current checked development contains 166 Lean sources,
3,772 public theorem reports and 6,119
module-owned declarations (4,121 theorems). All 152
historical drafts have audited integrated successors; 45 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged. This integration adds no newly
mapped whole manuscript assertion.

The complete finite-expansion clause now has generic checked proofs, exact
scalar and native-section meanings, and reproductive membership. Its meaning
quantifies every indexed source section and every finite presentation of that
section. The finite list may have arbitrary length and arbitrary complex rows,
including the empty list. The theorem relates the whole transported section
sum to the pullback section, rather than selecting a particular presentation
or reading only one point. A singleton expansion recovers the underlying
kernel identity; the converse holds for every finite presentation.

The generic finite-sum checker applies checked equality proofs row by row.
Its scope check keeps bound variables out of ambient parameters, guards and
premises. Complete problem/proof numeral decoders retain all six problem
fields and the finite binders, reject malformed or trailing payloads, and have
unconditional roundtrip and injectivity proofs. Native rows consist of actual
scalar sections; the interpreted conclusion equates entire section sums.
Both code sections, every original source section and all valuation registers
persist through the same execution datum and exact history.

A separately labelled external assembly now derives a unique full reproductive
Specification output from arbitrary accepted companion and expansion proofs
for an admitted source. It uses one companion, one matrix and one output across
all clauses. Its uniqueness proof uses the checked companion statement. This
is an external Lean assembly of accepted clauses; the whole Specification is
not yet a single numerically encoded, checked and reproductive proposition.
The separate typed joint-sentence experiments are not integrated here.

The audit has 1,119 selected report locations.
The 60
distinct new roots comprise 27 ordinary
routes and 33 context diagnostics;
the ordinary routes are also checked in the construction audit. The
193 new per-declaration policy
gates are counted separately. The external assembly's eight declarations and
seven selected routes are labelled explicitly. Exact inherited scalar,
section-definition, finite-presentation existence and admission/history support
remain recorded. Pure generic acceptance and semantic soundness routes exclude
fixed target certificates and old substantive transport or Specification
conclusions. Actual member/source wrappers retain their exact inherited datum
basis paths, including pullback_section; no blanket independence is claimed
for those wrappers. Nine inherited admission/history endpoints retain exactly
their predecessor support sets.

The four new core/codec modules have empty builtin and independently memoized
axiom sets. The fresh isolated foundation audit covers
28 modules and 1,470
declarations (490 theorems), all with empty axiom
sets inside the trusted Lean kernel. The full geometry still retains its
measured scalar, section, logical and library dependencies.

All 5,926 previously owned declarations retain their raw compiled statements,
bodies, ownership and axiom sets. All 1,032 previous selected route records,
327 defining-clause owner gates and 409 kernel-return owner gates, including
the two shared old equations, remain exact. Only the umbrella import list
changes among old sources. Historical proof packages and claims are preserved.
The raw 1,830-file original snapshot is reported literally, including metadata
drift; all 1,823 nonmetadata originals and all 461 copied Drk files are rechecked.
This work did not edit the original development or any expected snapshot hash.

The remaining internalization target is one checked native Specification with
shared companion/output and all clauses. Input kernel, unit-phase and
unit-direction admission foundations, primitive-realization coverage,
selection and uniqueness, and scalar/logical/section foundations remain open.
The present results do not derive all mathematics or Lean's checking rules
from the datum.
