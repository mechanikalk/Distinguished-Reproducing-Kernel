# Yang--Mills Lean premise audit

27 October 2026. Scope: every theorem in the downstream `YangMills` library,
the 24 supporting upstream endpoints in `checks/All.lean`, their checked
proof dependencies, and the definitions that give the finite result its meaning.
The frozen supplier is the reviewed v2 snapshot, not the expanding active DRK tree.

## Finding

The finite rate and Casimir bounds do **not** import an unproved positivity,
spectrum, selection, admission, matching, or physical mass-gap premise. Their
proofs calculate exact sum-of-squares identities for concrete matrices and
then use nonnegativity of squared complex moduli. The lower endpoint and the
gap are attained by explicit vectors. No mathematical proof needed replacing.

This does not mean every supporting lemma has no hypotheses, or that the
physical Yang--Mills identification follows. The distinction is part of the
audit, not a premise inserted to complete that identification.

## Upstream trace supplier, 28 October

The trace-zero condition of the generic inequality is supplied by the existing
construction on the excited radial sector. The upstream theorem
`NativeRadialSymbol.radial_eigen_weighted_gram` proves
`V* W V = diag(10,5/2,70/27,35/4)`. Since its first column is the constant
vector e, the first row gives `radialTrace (V a) = 10 * a 0`.
Thus every linear combination of columns 1, 2 and 3 has trace zero.
Invertibility of V proves that these combinations exhaust the trace-zero
radial space. This is a consequence of the existing eigenbasis, not an
additional selection or admission premise.

`YangMills.UpstreamTraceZero` exposes this connection and applies the existing
gap inequalities to that full sector. Its gap theorems take only the three
complex mode coefficients; callers do not supply a trace-zero proof. The
generic inequalities remain useful for arbitrary vectors when accompanied
by their explicit domain condition.

The return-generator trace theorems concern other operators. In particular,
`TraceRequirementIdentification.generator_trace_does_not_force_readout_trace`
already distinguishes generator trace from readout trace, and
`GeneratorWeightedTrace.native_trace_at_two` simultaneously proves inserted
generator trace zero and ordinary section-readout trace `25/3`. They cannot
replace the radial eigenbasis connection. The constant radial vector has
trace 10, so no trace-zero theorem can hold for every radial vector.

## Complete downstream hypothesis inventory

Arguments such as `v : Fin 4 → ℂ`, `μ : ℂ`, and `κ : ℝ` quantify the objects
of the theorem. The following table lists all additional proof arguments.
All unlisted downstream theorems have no explicitly declared proof argument.
Unfolding a property can expose its logical antecedents: for example,
injectivity says that equal images imply equal inputs. Such antecedents are
retained in the machine report and are not an externally supplied trace or
spectral assumption.

| Theorem in `YangMills` | Proof arguments |
| --- | --- |
| `NativeRadialGap.trace_zero_gap` | `radialTrace v = 0` |
| `NativeRadialGap.quadratic_gap` | `radialTrace v = 0` |
| `NativeRadialGap.positive_energy` | `radialTrace v = 0`, `v ≠ 0` |
| `NativeRadialGap.gap_of_weak_match` | `v ≠ 0`, `radialTrace v = 0`, `weakResidual μ v = 0` |
| `NativeRadialGap.gap_of_eigenvector` | `v ≠ 0`, `radialTrace v = 0`, `radialMatrix.mulVec v = μ • v` |
| `NativeRadialGap.scaled_gap` | `0 ≤ κ`, `radialTrace v = 0` |
| `NativeRadialGap.three_quarters_gap` | `radialTrace v = 0` |
| `NativeRateGap.trace_zero_rate_floor` | `radialTrace v = 0` |
| `NativeRateGap.half_excitation_gap` | `radialTrace v = 0` |

Trace zero specifies the complement of the constant radial mode in the
stated rank metric. It cannot be dropped: the constant mode attains the
raw half-unit floor and has zero excitation energy. Nonzero is required
for strict positivity and division by the norm. Matching and scaling
conditions occur only in the explicitly conditional auxiliary lemmas;
they are not inputs to the main rate or Casimir bounds.

In particular, `half_floor` proves `E_A(v) ≥ (1/2) N(v)` for every vector.
The number 1/2 is the minimum eigenvalue, equivalently the least Rayleigh
quotient `E_A(v)/N(v)` for nonzero vectors. It is not the minimum of the
unnormalized quadratic form over all vectors: that is zero at the zero vector.

## What the imports actually supply

Paths in this section are relative to `upstream/drk-hilbert-polya`.

* `HilbertPolya/NativeRadialSymbol.lean:96–164` explicitly defines the
  radial matrix C, eigenvector matrix V, and positive-rate matrix A. It
  proves `CV = V diag(0,3,8,15)`, weighted orthogonality, invertibility of V,
  `4A²−I=C`, and `AV = V diag(1/2,1,3/2,2)`. These are proved identities,
  not fields in a requested spectrum certificate.
* `HilbertPolya/NativeCasimirQuadratic.lean:17–74` explicitly defines
  `W = diag(1,2,3,4)` and N, proves its positivity, and calculates the
  Casimir quadratic form as a sum of three squared differences.
* `Drk/Papers/NoFreeParameters/CompactCubicSections.lean:18–34,109–129,178–191`
  defines the compact two-coordinate cubic carrier and proves its dimension
  and equality with the whole span of this kernel's sections.
  `CompactCubicQuotientMetric.lean:33–71` constructs the feature metric and
  proves its reproducing-kernel correspondence.

These definitions are **construction choices**, not logical hypotheses.
That distinction matters for interpretation. The main inequality calculates
on the specified C, A and W; it does not prove that physical dynamics must
choose those matrices. Specifically:

1. `HilbertPolya/ResponseJet.lean:37–40` defines a formal differential
   expression. `NativeRadialSymbol.lean:173–182` proves its action on the
   calculated radial symbol jets. This is not a derivation of that expression
   from the reproductive time return or the physical Yang--Mills action.
2. The concrete A chooses the positive branch and a normalization. Its
   independently proved eigenvalue and quadratic identities justify its
   finite floor, but do not derive physical time units. Defining
   `H = A−(1/2)I` subtracts that proved floor; the gap above it is then
   separately proved, not included in the definition.
3. The rank weights are consistent with the ranks of the four degree
   projections. The new operator-coordinate and ordinary-trace identities
   are proved. A Lean theorem identifying this norm with the actual feature
   realization's Hilbert--Schmidt norm was not found in the reviewed path;
   this stronger provenance bridge must not be advertised as formalized.
4. Radial vectors encode section **operators** `∑ v_j P_j`, not the original
   ten-dimensional section states. The constant radial vector encodes the
   identity operator; calling it the physical vacuum needs an identification.

None of these missing identifications is assumed by the finite bound.

## Conditional upstream results kept separate

* `ConstructedCandidateExclusion.compact_four_family_certificate` takes
  distinct real coordinates, degree at least two, quaternionic dimension
  at least two, and admitted-domain records for its displayed constructors.
  It does not classify arbitrary kernel/action laws.
* `ConstructedSelection.unit_trace_admission_iff_dimension_two` is an
  unconditional equivalence, but its left side explicitly requires a unit
  anchor, trace-balanced generator, and nonempty admitted domain for the
  specified proposal. Those qualifications belong to the statement.
* `Closure.AdmittedDomain` (`Drk/Papers/DistinguishedReproducingKernel/Closure.lean:55–60`)
  packages well-definedness, carriage, and prior exact production. A field
  in this record is still an assumption for a theorem taking an arbitrary
  such record. Forward continuation is a separate branch condition.
* `HamiltonianReturn.hamiltonian_isHermitian` requires skew-adjoint Q;
  `actual_exponential_return` and `actual_hamiltonian_regenerated` require
  an admitted input. `GlobalReturnSuccessor.Admitted` specifies the cubic
  kernel, a valid unit frame and generator compatibility. These are return
  theorems, not identifications of A with a physical Hamiltonian.
* `CompletedReadoutBridge.spectral_certificate_of_projectorResponse_zero`
  requires the particular finite endpoint zero equation. It derives its
  positive metric and spectral consequences; it does not take positivity
  as an additional premise or identify arbitrary arithmetic zeros.
* `CriticalLineEnergyNecessity.positive_energy_iff_critical_line` is an
  equivalence about a positive diagonal metric for a specified two-component
  response operator. It is not a physical Hamiltonian positivity statement.

The concrete `fullPacket_specification`, quarter-pullback, matrix and cubic
dimension results supply their own witnesses. None of the conditional
selection, return, or endpoint-zero results above is consumed by the main
finite gap proof.

## Reproducible safeguards

`make check` retains the frozen-source, isolated-build and transitive kernel
axiom checks. The only allowed foundational axioms are `propext`,
`Classical.choice` and `Quot.sound`; no project axiom or `sorryAx` is allowed.

`checks/NoPremiseContracts.lean` contains complete, independently written type
contracts whose right sides are existing theorems. They make the expected
domain conditions reviewable and reject added proof or structure arguments.
They add no new mathematical assumptions or named theorems to YangMills.

`scripts/PremiseAudit.lean` reads elaborated theorem types and all checked
constant dependencies, including types, proofs, opaque bodies and inductive
constructors. It records every binder, identifies proposition binders, and
expands direct structure fields for inspection. Module ownership includes
private declarations and declarations outside the YangMills namespace.
The module inventory must cover every downstream mathematical source file.
`scripts/check.py` verifies the reviewed downstream signatures and dependency
inventory in `checks/premise-contract.json`. Exact kernel-type fingerprints
accompany the readable types, so pretty-printer omissions cannot conceal a
signature change. The contract also pins the reviewed
downstream mathematical source hashes; the supplier hashes are already
frozen. A source change therefore requires an explicit contract review,
including changes inside definitions whose names and exposed types remain
the same. Type and dependency comparisons alone would not detect every
semantic change to a definition.

The machine-readable result is `verification/premises.json`. Its full
theorem types retain quantified conditions inside equivalences, implications
and existentials, which a top-level binder count alone would miss. Source
review of the definitions remains necessary: dependency inspection cannot
prove that a chosen matrix is the physical Yang--Mills Hamiltonian.

The 27 October `make check` passed: 47 endpoint types and axiom reports,
16 typed contracts, all 43 downstream declarations (including 13 generated
theorem helpers), 37,648 checked constants, and 133 frozen source hashes.
The dependency closure contains 731 project constants. No loaded project
axioms were found; only the three allowed foundational axioms occur in the
proof closure. All 126 imported Lean sources still matched their live v2
supplier at that audit. The two mathematical proof files were unchanged then.

`verification/result.json` records the current run status; `premises.json`
is the last successful detailed report, with its timestamp and source hashes.
The driver refuses Python optimization, which would otherwise disable its
assertions, and records running/failed status instead of leaving an older
successful run looking current.

The 28 October extension passed `make check` with 53 endpoint audits
(29 downstream results), 21 typed contracts, 37,746 checked constants and
all 133 frozen source hashes. The new six endpoints compose existing
suppliers; the original 23 theorem interfaces and dependency inventories
were checked unchanged. The prior audit is preserved under
`verification/history/2026-10-27/premise-audit`; the reviewed extension is
recorded in `verification/trace-supplier.json`.
