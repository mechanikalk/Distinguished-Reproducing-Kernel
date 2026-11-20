# Inherited domain contracts of the concrete particle endpoints

Date: 2026-10-27.

The concrete endpoints reviewed here introduce no additional unproved model
premises beyond their specified constructed domains. They are not propositions
about arbitrary raw data without conditions. Several conditions are carried by
subtypes, group membership, linear-map types, and the source's definitions.
Those conditions must remain visible when interpreting the theorems.

The top-level proposition-argument guard in `sources/premise-endpoints.json`
is a regression check, not a complete assumption audit. In particular,
`s : AdmittedState`, `A : SU n`, and `v : Positive` contain mathematical
restrictions even when a theorem has no separate `h : Prop` argument.

The separate [proof-dependency guard](../scripts/check_proof_dependencies.py)
checks compiled local type/body references against the
[reviewed policy](../sources/proof-dependency-policy.json), including source
hashes and caller sets for conditional helpers. The current
[report](../verification/proof-dependencies.json) records 152 reviewed roots,
1,498 reachable local declarations, 87 pinned source modules, and seven helper
caller sets; thirteen adversarial regressions test the guard. These roots include
definitions and conditional intermediate lemmas as well as concrete endpoints.
The guard does not extract application arguments or establish physical
correspondence: Lean checks proof applications, and the present domain audit
and discharge ledger record their mathematical scope.

The DRK sources discussed below are the byte-preserved October 23 reduced
sources bundled in this package. The Hilbert–Pólya sources are the separately
recorded extension slice. No claim below depends on treating an early module
header as evidence that a later source theorem is absent.

## 1. Raw states and the admitted domain

The original [GlobalReturnSuccessor](../Drk/Papers/NoFreeParameters/GlobalReturnSuccessor.lean)
defines, at lines 32–39 and 69–73:

- `Vec := Fin 2 → ℂ`;
- `Kernel := Vec → Vec → ℂ`;
- `sectionSpan compact := span ℂ (range (kernelSection compact 3))`;
- a `State compact Index` with an internal kernel, a complex phase, a direction
  in `Vec`, and `Index → sectionSpan compact` as its section content.

Thus the raw state type already uses complex dimension two and the algebraic
span of the specified cubic kernel sections. It does not quantify over every
possible carrier or every scalar function as section content. `Index` is an
arbitrary type: there is no hidden finiteness, nonemptiness, or three-slot
condition on the indexed content. The raw kernel, phase, and direction fields
need not satisfy admission.

`ValidFrame`, in the same file at lines 92–93, is exactly

```text
‖s.phase‖ = 1 ∧ ∑ i, Complex.normSq (s.direction i) = 1.
```

[IntrinsicPhaseSuccessor.GluedAdmitted](../Drk/Papers/NoFreeParameters/IntrinsicPhaseSuccessor.lean)
at lines 27–28 adds `s.kernelIn = kernel compact 3`.
[AdmittedAction.AdmittedState](../Particles/AdmittedAction.lean), lines 33–35,
is the subtype carrying these three conditions. Reading `s.property` retrieves
the existing admission certificate; it does not prove that every raw `State`
has a unit phase, unit direction, or canonical kernel.

The admitted type is inhabited and dynamically preserved by existing proofs:

- [ModeReconstruction.seedState](../Particles/ModeReconstruction.lean), lines
  80–82, uses the canonical kernel, phase `1`, direction `![1,0]`, and zero
  indexed sections; all three conditions are proved directly.
- `IntrinsicPhaseSuccessor.glued_step_admitted`, lines 39–44, proves that the
  actual successor preserves these conditions.
- `AdmittedAction.act_admitted` proves preservation under the existing shared
  unitary frame action, using kernel invariance, determinant modulus one, and
  norm preservation.
- `MatterRepresentation.contents_surjective` shows that arbitrary indexed
  members of the existing section span occur in actual modes. Admission does
  not impose an additional restriction on those section entries.

For `compact = false`, these definitions are algebraic chart functions and
finite section spans. They do not by themselves establish a completed Bergman
space, a measure, or an analytic boundary domain.

## 2. Generated matrices and normalized modes

The companion is the explicit formula
`companion δ u = ![-δ * star (u 1), δ * star (u 0)]`.
[CarriedAnchorFrame](../Drk/Papers/NoFreeParameters/CarriedAnchorFrame.lean)
proves orthogonality, determinant, and frame unitarity from that formula.
Its `pairBlock_trace` and `tangentGenerator_eq_pairBlock` calculate trace
balance for every phase and direction; no admission hypothesis is needed for
this trace calculation.

[ModeReconstruction](../Particles/ModeReconstruction.lean), lines 14–41,
constructs the frame, full frame, tangent return, and carrier return from an
`AdmittedState`. The unitary membership proofs for these matrices use the
existing admission certificate and source algebra. The packet slots are not
independently supplied matrices at this boundary.

The auxiliary `Data` structure contains unitary-valued matrix slots but does
not require those slots to match its state. The actual `Mode` type is the
**range of `reconstruct`**, lines 48–50. Its range witness says that every slot
comes from one admitted state. `stateEquiv`, lines 70–74, proves an equivalence
with the admitted state type, and `reconstruct_toState` recovers the entire
packet. There is no extra compatibility axiom hidden in `Mode`.

[DRKConstructionBridge](../Particles/DRKConstructionBridge.lean) supplies:

- `actual_proposal_is_family_instance` and `actual_family_output`: the same
  source constructor and actual produced state;
- `actual_pair_spans_tangent`: full pair span from the actual exact event;
- `actual_return_certificates`: unitarity and square minus identity from that
  event, with trace and determinant calculated for the same packet matrix;
- `recovered_phase_eq_carried`: the source's recovered phase equals the stored
  phase, rather than introducing another phase;
- `mode_return_eq_state_generator` and `mode_successor_section`: the retained
  return and section transport are exactly those of the source state.

The scalar `-1 ≠ 0` is numerical. These results require neither a separately
chosen quadratic scalar nor an independently supplied trace, determinant,
unitarity, or generator-identification certificate. They still concern the
admitted domain described in section 1.

## 3. Unitary groups, determinant comparison, and the orbit extension

[UnitaryTools](../Particles/UnitaryTools.lean), lines 13–27, fixes
`FrameIndex = Fin 2` and `CarrierIndex = Fin 2 ⊕ Fin 1` and defines:

- `U n` as the complex matrix unitary group. Membership carries
  `A† A = I` and `A A† = I`.
- `SU n` as the kernel of its determinant homomorphism into `Circle`.
  Membership additionally carries determinant one.
- `Circle` is Mathlib's complex unit circle; its norm-one condition implies
  nonzeroness and the conjugate/inverse identities used in the proofs.

Consequently, a theorem taking arbitrary `A : SU n` or `z : Circle` is restricted
to those group elements. It has not proved that an arbitrary input matrix or
complex number has those properties. For the generated frame and return, the
membership proofs are supplied by the concrete construction. `scalar` proves
unitary membership of scalar matrices, and `sixthRoot_pow` proves the equation
for its constructed circle sixth root.

[DeterminantComparison.Group](../Particles/DeterminantComparison.lean), lines
10–23, is the subgroup of `U CarrierIndex × U FrameIndex` with equal
determinants. `mem_group` proves that equivalence. `shared` lands in the group
using `SharedCarrierFrame.carrier_det`. In
[ConcretePremiseDischarge](../Particles/ConcretePremiseDischarge.lean),
`comparisonReference_eq_one` calculates the actual full-frame/frame
determinant ratio. `split_comparisonReference` proves its transformation law,
and `split_preserves_comparison_iff` identifies its stabilizer. Choosing this
specified readout does not identify an unspecified physical comparison law.

[ModeOrbit](../Particles/ModeOrbit.lean) is a distinct constructed domain:

- `Coordinates`, line 18, is `SU CarrierIndex × AdmittedState true Index`.
- `place`, lines 20–25, retains the state and frame, places the full frame, and
  conjugates the carrier return by the same determinant-one placement.
- `Orbit`, line 108, is the range of `place`.
- `place_mem_orbit` and `orbit_eq_range`, lines 87–105, prove equality with the
  comparison orbit of the normalized construction.
- `coordinatesEquiv` supplies unique coordinates. `orbit_generated` and
  `orbit_minimal` prove generation and minimality relative to this action.
- `successor_extends` and `successor_equivariant` prove agreement with the
  original dynamics and covariance. `successor_unique` characterizes this
  extension among maps having those two properties.
- `orbit_strictly_larger`, lines 232–241, proves that this is a proper extension
  of normalized `Mode`, not another description of exactly the same packets.

There is therefore no independent placement-compatibility premise, but there
is an explicit enlargement to a generated orbit. The existence of this orbit
does not identify it as a physical particle space or make the full comparison
group an action on the smaller normalized domain.

[RankPairQuotient](../Particles/RankPairQuotient.lean) uses the typed cover
`SU CarrierIndex × SU FrameIndex × Circle`. Its covering map, surjectivity,
kernel description, and quotient equivalence are proved. The primitive sixth
root is constructed by `Circle.exp (2*pi/6)` and its primitivity is proved;
the six phases are not assumed to exist. These are statements about the stated
groups and conventions, not a supplied particle charge table.

## 4. Original closure and analytic interfaces

The October 23 reduced
[Closure](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean) retains
the complete original interface structures:

| Interface | Conditions/data carried by the interface | Supplier in the concrete construction |
| --- | --- | --- |
| `ClosureProposal` | A kernel, its nonzero certificate, a carriage relation, and a partial action | `GlobalReturnSuccessor.proposal` supplies the canonical kernel and computes its returned kernel; `canonical_nonzero` evaluates at the origin. `gluedProposal` computes the action from each input's own generator. |
| `AdmittedDomain` | An admitted predicate; definedness, carriage, and an admitted exact predecessor for every admitted state | `GlobalReturnSuccessor.domain` constructs the predecessor and proves its exact output; `IntrinsicPhaseSuccessor.gluedDomain` transfers it to the state-generated action. |
| `ReproductiveBranch` | Nonemptiness and continued exact return within the admitted domain | `IntrinsicPhaseSuccessor.glued_branch` gives the explicit seed and uses the proved exact return and renewed admission. |

An arbitrary instance of these structures can contain supplied proof fields.
The concrete endpoints use the particular proved constructors above. The
`Zero State` instance only totalizes `successor` outside defined outputs;
the concrete action is always `some (...)`, so no zero fallback supplies an
admitted history.

[Analytic.Presentations](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean)
contains a presentation type for each state, a nonempty certificate, and its
evaluations. `Realizes` is the proposition identifying exact action outputs
with common presentation limits. It is not a certificate automatically
obtained by naming an arbitrary presentation family.

For the actual construction:

- [GeneratedSectionPresentations.Expansion](../Drk/Papers/NoFreeParameters/GeneratedSectionPresentations.lean),
  lines 19–20, carries the equality between a finite kernel-section expansion
  and the input section. `expansion_nonempty`, lines 24–27, derives its existence
  from section-span membership. The indexed presentation exists by choice of
  one such expansion per existing content entry.
- `transported_expansion` and `value_eq_actual_output` prove equality with the
  common pullback and complete actual output.
- `presentations`, lines 89–93, uses these exact finite values as a constant
  sequence indexed by natural numbers. `presentations_realize`, lines 97–117,
  proves `Realizes` using constancy and uniqueness of limits.
- Its generic topology and Hausdorff typeclasses are instantiated in the
  concrete bridge by
  [ActualStateTopology](../Drk/Papers/NoFreeParameters/ActualStateTopology.lean),
  lines 26–43: the topology induced by the tuple of all four state fields,
  using ordinary product, pointwise, and subtype topologies. The field tuple's
  injectivity proves the Hausdorff instance. The natural-number `atTop` filter
  supplies its standard nontriviality instance.

Thus the concrete bridge requests no arbitrary `Realizes`, Hausdorffness,
presentation-existence, branch, or history certificate. Its result concerns
these finite presentations and this specified topology. It does not establish
convergence of arbitrary analytic expansions or the admissibility of every
presentation law.

`ReproductiveSpecificationSymmetry.Specification` contains input admission,
an orthogonal companion with the carried determinant, and the calculated laws
for all output fields and section expansions. `actual_output_satisfies` proves
these laws for the constructed successor. `specification_iff_actual_output`
identifies precisely the admitted graph of that action. Unique histories are
proved for this specification; the definition is not a universal uniqueness
axiom for every conceivable DRK construction.

## 5. Dimension selection retains its source family

[GlobalReturnSelection.proposal](../Drk/Papers/NoFreeParameters/GlobalReturnSelection.lean),
lines 16–41, specifies complex coordinates of variable dimension, the kernel
`kernel compact (m+1)`, the trace-corrected pair generator, and the evaluated
pullback of the input state's carried kernel. Its additional state predicate
and whole-state successor are explicit family parameters.

[ConstructedSelection.unit_trace_admission_iff_dimension_two](../Drk/Papers/NoFreeParameters/ConstructedSelection.lean),
lines 50–64, proves exact selection within the family admitting a unit anchor
and a trace-balanced generator. Those conditions appear inside the theorem's
existential statement; moving them there does not remove them from its scope.
`SelectedGeneratorIdentification.selected_admitted_identification` derives the
unique phase, maintained cubic kernel, and section evaluation for the same
admitted candidate. Its quadratic follows from the actual predecessor event.

The particle bridge supplies the unit certificate from the original admitted
subtype and calculates the trace for its companion-generated return. This
connects the already constructed state to the actual source proof. It does not
derive the family profiles, unit-anchor condition, trace condition, complex
field, or pair-return law for every abstract `ClosureProposal`. Nor does applying
the source theorem to an already fixed `Fin 2` state create a second,
dimension-free selection theorem.

## 6. Positive radial carrier and the Hilbert–Pólya response graph

[RadialSelection.Positive](../Particles/RadialSelection.lean), lines 25–30,
is the subtype of `Fin 4 → ℂ` belonging to the **range of the existing
`radialMatrix.mulVecLin`**. Membership means that some ambient vector maps to
it. Neither dimension three nor positivity of a spectral value is a field
assumed in this type.

`synthesis_mem` proves membership of the calculated columns;
`analysis_synthesis` and `synthesis_analysis` prove both coordinate inverses.
They yield `positiveCoordinates`, dimension three, and exact conjugacy of the
restricted operator. `positiveRadial_charpoly` and the eigenspace theorems then
calculate the three simple positive values and their one-dimensional spaces.
`radial_kernel_line` identifies the deleted constant radial mode. The metric
is the restriction of the existing projection-rank metric with weights
`1,2,3,4`; its positive definiteness and adjoint identity are calculated. This
is not an assertion about a different scalar-symbol integration metric.

The imported matrix is connected to actual degree-projection symbols by
`NativeRadialSymbol.projection_symbol` and `radialCasimir_matrix`.
`fullPacket_specification` proves that their packet satisfies the source's
reproductive specification. The radial differential expression is the
specified formal response operator in the Hilbert–Pólya extension. The present
result does not select a unique such operator from the weakest abstract DRK
interface.

More specifically, `radialCasimir_matrix` computes the explicitly defined
`ResponseJet.bandCasimir` on the actual kernel-symbol jets. The standalone Lean
chain does not yet derive this differential expression from the kernel metric
as its Laplace–Beltrami operator. The upstream analytic calculation in
`research/hilbert-polya/notes/native-radial-response-calculation.txt` supplies
context, but is not itself that formal bridge. This is an explicit operator
definition and a missing geometric identification, not an extra hypothesis
used by the matrix computation.

The target `ResponseJet.KernelScaleJet` is simply a pair of formal power
series. It has no hidden convergence, square-integrability, self-adjoint-domain,
or physical boundary requirement. The normalized response is explicitly
constructed and its recurrence and generator equations are proved.

[RadialResponseBridge](../Particles/RadialResponseBridge.lean) restricts the
existing `compactResponseGraph` to this exact range. `positiveRate_val` proves
agreement with the actual compact-rate matrix; `graph_injective` and
`generator_graph` prove an injective operator intertwiner. `eigenvector_graph`
identifies entire normalized jets, using the source's verified normalization
and uniqueness theorem. The graph condition and positive square-root branch
are explicit calculated construction choices, not assertions that every formal
jet or physical state lies in this graph. The scalar Casimir equation alone
does not force the sign of the selected positive square-root branch.

The positive-root predicate in `three_positive_roots` is explicitly `0 < x`.
No physical admissibility predicate, mass assignment, or three-generation
condition is substituted for it.

## 7. Section blocks, linear readouts, and ordinary typeclasses

`MatterRepresentation.Matter` is the original `sectionSpan true`, not an
assumed particle table. Its equivalence with ten coefficients is proved from
the maintained kernel. `MatterDecomposition.BlockIndex d` contains precisely
the coefficient indices whose actual total degree is `d`; `Block d` is the
function space on those indices. The split, inclusion, homogeneity criterion,
and invariant transport are proved. `d : Fin 3` used as `d.succ` selects degrees
one through three, not three independent physical generations.

`Module.Dual ℂ V` contains **complex-linear** scalar maps. The invariant-scalar
equivalences therefore do not concern arbitrary nonlinear physical readouts.
For generic supplied dual vectors, invariance remains the property being
characterized by the equivalence. For the specific `sectionOrigin`, linearity
and invariance are proved from evaluation at zero and the actual pullback;
`positiveBlockOrigin_zero` derives vanishing on positive-degree blocks.
`sectionOrigin_constant` explicitly shows that the full reducible carrier
still has a nonzero origin readout. No unidentified physical boundary
functional is assumed to equal this evaluation.

Finite indices carry their usual bounds. The `Fintype` and `DecidableEq`
instances for the displayed `Fin` and sum types, algebraic structures on
`ℂ`, and finite-dimensional module instances are standard concrete instances.
The compact Hilbert carrier uses the kernel-derived coefficient metric and its
proved equivalence with finite complex Euclidean space. No arbitrary metric
or additional positive-definiteness certificate is supplied to the concrete
section-unitary endpoint.

The kernel-depth bridge takes an unrestricted real parameter and evaluates the
existing noncompact kernel on the explicit curve `(tanh(r/2),0)`. Its in-ball
property, positive square-root identity, and origin normalization are proved.
The curve, its parametrization, and this scalar readout are specified objects;
no distance, physical mass, or free normalization constant is asserted.

## Review conclusion

No additional unproved physical premise or opaque model axiom was found in
the reviewed concrete endpoint chains. The listed domain restrictions and
constructed-object choices remain part of what the theorems say. The standard
logical foundations reported by the axiom audit are separate from these
semantic contracts.

In particular, these results do not support the universal claim that arbitrary
raw states, arbitrary closure proposals, arbitrary analytic presentations, or
arbitrary physical readouts satisfy the concrete conditions above. The absence
of such a universal identification is not a no-go theorem about the full theory.
