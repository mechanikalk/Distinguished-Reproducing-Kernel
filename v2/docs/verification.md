# Intake, foundation, and candidate-test verification

September 18, 2026.

- `make check` passes with Lean 4.29.1 and warnings treated as errors.
- All 72 imported files match their recorded SHA-256 hashes. Original source
  files also still matched those hashes at completion.
- The FPL, thermodynamics, and Logicality PDFs match the MD5 checksums supplied
  by Zenodo's latest-version records. Those records resolved to 20596855,
  19645642, and 20703221 respectively.
- PDF title pages were rendered and inspected. Page counts are DRK 9,
  FPL 12, thermodynamics 17, and Logicality 12. No PDFs were rewritten.
- All eleven new structural theorems report **no axiom dependencies** under
  Lean's `#print axioms`. No `sorry`, `admit`, `axiom`, or `unsafe` declaration
  occurs in the active Lean sources.
- The original DRK structural files still import only Lean `Init`. The new
  FPL boundary and radial tests add pinned mathlib v4.29.1 at revision
  `5e932f97dd25535344f80f9dd8da3aab83df0fe6`. Historical algebraic sources and
  the parent fpl formalization remain outside this build. Dependencies were
  cloned from the matching cache into a separate v2 cache; the lockfile pins
  the complete dependency set.
- The structural checks include an admitted stationary branch and arbitrary
  finite past/future chains. This demonstrates the lack of a strict-growth
  consequence in the abstract DRK interface; it is not an intrinsic analytic
  realization and says nothing by itself about joint FPL C1–C6 sufficiency.
- New documentation links were checked after the candidate-test additions.
  Historical copied algebraic documentation was not rewritten.

The [joint-test report](../papers/no-free-parameters/joint-test.md) adds
all-dimension boundary-center results, unitary/bracket covariance, a linear
readout obstruction, normalized radial mass, and an exact radial cutoff
integral with a divergent boundary limit. The seventeen new theorem reports
use only standard mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`).
The check script rejects custom axioms and `sorryAx`. Finite exact arithmetic
independently checks 461 monomial moments and five complex metric determinants
for dimensions 1–5. See [the detailed scope](../papers/no-free-parameters/verification/README.md).

The [matrix examples](../papers/no-free-parameters/matrix-examples.md) add
exact checks of nine SU(n,1) matrices in dimensions 1, 2 and 3, 45 affine
Jacobians, and 225 ordered kernel pairs. The written block-matrix derivation
establishes the covariance identity generally for these examples. No Hilbert
normalization or DRK whole-state action is introduced by those calculations.

Following the author's instruction to restore C7, the
[exhaustion module](../Drk/Papers/NoFreeParameters/Exhaustion.lean) adds five
audited theorems. They prove n=2 from C7, a complex absorber line and the CR
response count, exclude n=1/n≥3 under those inputs, and give a concrete
response-only model. The checks also reject C7 for a full two-dimensional
complex response with a one-dimensional absorber. C7 is a theorem hypothesis,
not a global axiom or a claimed consequence of C1–C6.

The [C4–C6 derivation](../papers/no-free-parameters/c4-c6-derivation.md) adds
21 audited theorems: nine analytic/integral results and twelve scalar-response
results. These check DRK presentation obstructions and their admission
consequences, exact reproduction through an isometric L² representation of
the kernel-generated RKHS, and the canonical real line constructed from a
nonzero scalar defect on a real Hilbert response space. Examples exercise
conflicting convergent presentations, a scalar correction, the zero-defect
case and a nonzero direction invisible to scalar response. The latter is a
response-only example, not a DRK counterexample. Dependencies are limited to
the same standard mathlib axioms. No C7 is used in these new derivations.

Not verified here: convergence or presentation independence of a concrete whole-state
closure operator, the full ball/RKHS geometry and polar-coordinate bridge,
kernel-generated existence, full C1–C7 selection/uniqueness, C7 as a derived result,
thermodynamic conclusions, Logicality metatheorems, or the old algebraic Lean
files. Their status is recorded in the paper claim tables.

The subsequent [construction audit](../papers/no-free-parameters/datum-construction-audit.md)
adds seven theorem reports. Five establish an integrable counting-measure
representation of the positive-kernel pairing, its basis independence and its
existence for H_K without a supplied L² isometry. Two prove a concrete positive
2×2 kernel has no scalar point weights making K diag(d) K = K. The check file
verifies the displayed entries and the nonnegative-weight specialization.
This is not a counterexample to the full DRK datum. The same standard axiom
policy applies, and imported sources remain unchanged.

The author's metric/measure preservation clarification adds two checked
theorems in `FixedMeasure.lean`: quadratic scaling of the scalar kernel
integral and uniqueness of its nonzero scalar normalization at the same
measure. `DerivationChecks.lean` now audits 23 theorems and checks that the
constant kernel 2 returns 4 under unit point mass. The preservation of the
manuscript metric under exact kernel return is recorded as a written argument,
not a checked complex-Hessian theorem. No whole-state convergence or dimension
selection is asserted by this normalization result.

September 20: the [joint C5–C7 development](../papers/no-free-parameters/joint-response-requirements.md)
adds 24 audited declarations in `JointResponseChecks.lean`: 21 mathematical
results and three logical bookkeeping results for the open necessity target.
They cover the nonzero section-phase derivative and real line, exact Gram
transport implying preservation of the full H_K norm, faithful response
transport, finite-channel exhaustion, the conditional dimension-two corollary,
contact response, and exhaustion in the optional scalar-correction route.
Tests distinguish kernel-preserving phase motion from pointwise fixation,
reject a projection losing response norm, and check contact response in
different horizontal dimensions. No full DRK realization is claimed by these
examples.

`make check` passes after these additions: 2904 build jobs, all six check files
(87 theorem dependency reports in total), all 72 source hashes and three
publication checksums, the 461 moment checks, and all matrix/Jacobian/kernel-pair
checks. Only the standard mathlib axioms occur; the three new logical results
use no axioms. Updated documentation links resolve. Full C5–C7 necessity from
the datum remains open at the action/response/channel identification, including
the real-to-complex response bridge; it is not supplied as a Lean axiom or proof
placeholder.

The subsequent [whole-state response bridge](../papers/no-free-parameters/whole-state-response.md)
adds 21 theorem reports. The response is computed from the actual partial
action; local formulas and stable analytic presentations identify that same
derivative. A reproductive branch supplies the pair derivative's zero kernel
component. A specified joint Gram/state-transport formula derives preservation
of the actual response norm, and retains the phase tangent at a nonzero
section-state. Local metric preservation, response-rank preservation, a
state-increment channel criterion, and the idempotent-predecessor restriction
are also checked. No intrinsic rank-one channel is asserted by these results.

`make check` passes after this follow-up: 2905 build jobs, seven check files
and 108 theorem dependency reports, all 72 imported-source hashes and three
publication checksums, and all existing exact moment and matrix calculations.
The new chart tests exercise a nonlinear derivative, a partial technical
domain, an isometric update retaining two directions, the actual pair-valued
derivative, and predecessor admission. They are not purported full DRK models.
Updated links resolve and no proof placeholder or custom axiom was added.

The [stationary-return follow-up](../papers/no-free-parameters/return-stationarity.md)
adds nine audited theorems in `ReturnBalance.lean`. Exact local return gives a
zero derivative, with a literal zero-gradient statement for scalar readouts.
A verified differentiable joint formula for the same return gives cancellation
of its horizontal and phase contributions. The converse establishes exact
return from stationarity throughout a connected open chart and one exact
anchor; renewed admission then supplies a structural reproductive branch.
At that stage, the intrinsic response formula, C5–C7 necessity and native
Euler identity remained open. The quadratic-return follow-up below now
proves the Euler statement under its explicit return-algebra premises.

`make check` passes after this addition: 2907 build jobs, eight check files,
117 theorem dependency reports, all 72 source hashes and three publication
checksums, and all existing exact moment and matrix checks. New examples
exercise nonlinear cancelling contributions, a zero-gradient readout, the
structural branch converse, and the distinction between stationarity and a
known exact return value. Dependencies use only standard mathlib axioms;
no proof placeholder or custom axiom was added. Updated local links resolve.

The [quadratic-return development](../papers/no-free-parameters/quadratic-return.md)
adds 28 audited declarations, including two constructed algebra/linear
equivalences. It proves the later working manuscript's scalar classification
from real dimension two, generation by Q, and positive periodic return.
The quadratic coefficients are derived, real roots and nilpotence are
excluded, and the complex algebra equivalence is constructed. The actual
exponential then gives both Euler half-returns, the trigonometric flow,
all return times, and least positive period. Nonzero cyclic exhaustion
constructs a complex linear equivalence with the whole response, yielding
complex dimension one; compatible real scalar multiplication is preserved.
The geometric count n−1 still enters explicitly in the n=2 corollary.

The new examples test the full implication for Q=2i and a cyclic module,
its frequency-dependent half-return and least period, the failure of positive
return for the real split generator (1,−1), and failure of cyclic exhaustion
for the scalar orbit of (1,0) in ℂ². Their 28 dependency reports contain only
`propext`, `Classical.choice`, and `Quot.sound`. No custom axiom or proof
placeholder is used. These examples and the theorem do not establish the
return/exhaustion premises from the DRK datum.

`make check` passes for this addition: 2911 build jobs, nine check files and
145 dependency reports in total, all 72 frozen source hashes and three
publication checksums, 461 monomial moments, and all existing metric,
matrix/Jacobian/kernel-pair checks. Updated local documentation links resolve.

The [joint metric/return argument](../papers/no-free-parameters/joint-datum-results.md)
adds eight audited theorems in `MetricReturn.lean`, plus a separately audited
negative-quadratic-relation classification helper in `QuadraticReturn.lean`.
The new route derives positive periodicity from quadratic generation, nonzero
response and preservation of the real response metric. It derives complete
horizontal cyclic exhaustion from metric preservation and containment of the
actual whole-state increments in the finite generated channel. The combined
branch theorem obtains stationarity, balance and nonzero horizontal response
before applying these results. Horizontal and whole-state charts have separate
types, linked by a real isometric embedding; the phase input is real.

The new examples exercise classification without a supplied return time,
exclusion of a real expanding scalar under metric preservation, the full
joint implication including the branch/balance step, and horizontal exhaustion
inside a larger whole-state chart retaining a separate real coordinate.
These are explicit algebra/chart/interface tests, not full DRK realizations.
Intrinsic quadratic generation, phase/flow identification, channel containment
and vertical exhaustion remain open; no new full-datum necessity is asserted.

`make check` passes: 2912 build jobs, ten check files and 154 dependency reports,
all 72 frozen source hashes and three publication checksums, all 461 monomial
moments, five metric determinants, five pair-invariance checks, nine matrices,
45 Jacobians and 225 ordered kernel pairs. New proof dependencies use only
standard mathlib axioms. No custom axiom or proof placeholder was added.
Updated local documentation links resolve.

The [recursive correction](../papers/no-free-parameters/recursive-closure.md)
adds 21 audited theorems across `RecursiveResponse.lean` and
`RecursiveJoint.lean`. Prior production and renewed admission give equality
of the admitted set with its actual produced image. The repeated response is
the derivative of the actual iterate, composed at successive produced states.
Metric preservation propagates its norm and retains nonzero variations.
Admitted curves propagate through the branch without an ambient-open-domain
assumption. Their same transported variations satisfy the joint
horizontal/real-phase return constraint at every subsequent event.

The checked recursive constraint space is an intersection of pulled-back
linear kernels. A later return failure excludes the original variation even
if the first constraint vanishes. Detection of every off-channel variation
at some later return gives exhaustion without a one-step channel bound. This
route is connected to the existing quadratic/metric/Euler theorem. Computing
the intrinsic coupled constraints, proving that future detection property,
and establishing quadratic generation and vertical exhaustion remain open.

`make check` passes: 2914 build jobs, eleven check files, 175 dependency
reports, all 72 imported-source hashes and three publication checksums, and
all existing moment, metric and matrix checks. The recursive test was then
strengthened so both initial coupled contributions are nonzero (+1 and −1),
while the transported contributions at the next event fail (−4 and +3).
That updated check file also passes with warnings treated as errors and all
21 dependency reports using only standard mathlib axioms. It is a structural
calculus regression, not a full DRK realization or counterexample. A nonlinear
test checks the true changing-state response product 8·4=32 against the
incorrect frozen product 4·4=16. Updated local documentation links resolve;
no custom axiom or proof placeholder was introduced.

The [section-state calculation](../papers/no-free-parameters/section-recursion-calculation.md)
adds fourteen audited theorems in `SectionRecursion.lean`. For an idempotent
produced-state action, predecessors fix admitted states. Differentiating along
admitted curves fixes their velocities without requiring ambient openness.
Every later state-dependent test on such a transported variation therefore
equals its initial value. For the source section-action formula, the entire
recursive ambient constraint space is ker C ∩ ker(CP); for its actual
returned-kernel derivative this space is the whole ambient space. The
calculation does not discharge full DRK response/admission identification or
the recursive exhaustion premise.

The new regression file checks a proper ambient projection and its
lower-dimensional admitted domain, including survival of admitted variations,
loss of a transverse ambient vector, and the distinction between an arbitrary
constraint and the actual kernel-return derivative. Its fourteen dependency
reports use only standard mathlib axioms.

`make check` passes: 2915 build jobs, twelve check files, 189 dependency
reports, all 72 frozen source hashes and three publication checksums,
461 monomial moments, five metric determinants, five pair-invariance checks,
nine matrices, 45 Jacobians and 225 ordered kernel pairs. All 96 local links
in the updated documentation resolve. No proof placeholder or custom axiom
was introduced; parent and frozen manuscript files were not edited.

September 21: the [joint gap audit](../papers/no-free-parameters/joint-gap-audit.md)
adds 22 audited theorems across `ResponseGap.lean` and `RecursiveJoint.lean`.
The latter proves that future detection is equivalent to horizontal cyclicity
under the other premises of the recursive theorem. The explicit example uses
a two-complex-dimensional Hilbert state chart with actual state update s↦-s,
proved equal to its scalar Euler half-return. Prior and future admission of
nonzero carried content, metric preservation, quadratic generation, Euler
identities, actual zero returned-kernel derivative and gradient, and nonzero
coupled balance throughout recursion are checked together. An admitted extra
direction remains outside the channel attached to every produced state.

This establishes a limit of the inference to whole-chart cyclicity. The chart
is not identified with C7's intrinsic boundary response, so surviving state
content does not establish a C7 obstruction. The example does not construct
intrinsic DRK generation, realize the integral/measure, or refute full DRK or
CH² selection. The full necessity target remains open.

`make check` passes: 2916 build jobs, thirteen check files and 211 theorem
dependency reports, all 72 frozen source hashes and three publication
checksums, 461 monomial moments, five metric determinants, five pair-invariance
checks, nine matrices, 45 Jacobians and 225 ordered kernel pairs. The new
proofs use only `propext`, `Classical.choice`, and `Quot.sound`; there are no
custom axioms or proof placeholders. All 107 local links in the updated
documentation resolve. Parent and frozen manuscript files remain unchanged.

September 21 correction: surviving state content is not automatically a C7
obstruction. `ResponseGap.actual_pair_derivative` and `actual_pair_response`
now explicitly prove that the example's pair derivative is (0,-v). Its extra
direction survives only in Σ′, with unchanged K and renewed admission.
The audit now distinguishes whole-chart cyclicity from C7's unidentified
intrinsic boundary response. The targeted module build and
`lake env lean -DwarningAsError=true checks/ResponseGapChecks.lean` pass,
including 24 dependency reports using only the standard axioms listed above.
No full-suite rerun was needed for this localized addition; the preceding
full-suite result records the state before these two new theorems.

September 21, produced-response derivation: `ProducedResponse.lean` adds six
checked results for the actual pair/state response correspondence, renewed
admission and the same recursive history. The response set is computed from
admitted curves; no absorber, channel, rank or future-detection hypothesis is
supplied. The checks exercise the surviving complex direction and a
lower-dimensional admitted domain. The latter needs no ambient-open admission.
This proves response retention in Σ′, not the geometric boundary line claim.
The active notes no longer list whole-state cyclicity, increment containment
or future detection as DRK requirements.

`PYTHONUNBUFFERED=1 make check` passes: 2917 build jobs, fourteen check files
and 219 theorem dependency reports; all 72 frozen source hashes and three
publication checksums; 461 monomial moments, five metric determinants, five
pair-invariance checks, nine matrices, 45 Jacobians and 225 kernel pairs.
The new proofs depend only on `propext`, `Classical.choice`, and `Quot.sound`.
All 176 checked local documentation links resolve. No custom axiom or proof
placeholder was added. Parent and frozen manuscripts were not edited.

September 22, mixed real–phase return invariant: `ReturnInvariant.lean`
characterizes exact Gram return within aI+bQ by a²I−b²Q²=I. The skew relation
is derived from differentiable maintained-kernel transport. A nontrivial
two-term return then derives the quadratic operator relation; nonzero response
makes its coefficient negative and gives a²+ω²b²=1. The determinant on a cyclic
real plane, composition and eigenfrequency restriction are also proved.
No boundary rank, cyclicity or full-datum realization is assumed or concluded.
Identifying this transport family with the intrinsic action remains open.

`PYTHONUNBUFFERED=1 make check` passes: 2918 build jobs, fifteen check files
and 235 theorem dependency reports, including sixteen for the new module.
Examples cover mixed coefficients, failure away from the invariant, frequency
scaling, reverse quadratic closure, composition, b=0 and unequal frequencies.
All 72 imported-file hashes and three publication checksums pass, together
with 461 monomial moments, five metric determinants, five pair-invariance
checks, nine matrices, 45 Jacobians and 225 kernel pairs. Only `propext`,
`Classical.choice` and `Quot.sound` occur in the new theorem dependencies.
All 104 local links checked in the updated notes resolve. No custom axiom
or proof placeholder was added. Parent and frozen manuscripts were not edited.

September 22, direct-selection clarification: the notes now distinguish the
C7 dimension-count proof from exclusion by the return invariant and the other
datum consequences. Counting response copies and proving exhaustion are not
prerequisites for the latter. The candidate-specific return defect is described
without asserting an exclusion already proved. This correction changes only
documentation; all 92 checked local links resolve. Lean sources and their
preceding full-suite result are unchanged.

September 22, direct kernel defect under the joint requirements:
`ReturnInvariant.lean` adds six proofs identifying the pointwise kernel defect,
equating its vanishing with Gram return, detecting a nonzero operator defect
on a kernel pair, and calculating the mixed/quadratic defect explicitly.
The examples exercise a nonzero (48/25)K defect and exclusion from one witness.
These are analytic tools, not a derivation of candidate-specific C1–C6 data.
The notes require the same construction to satisfy the full conjunction;
ordinary canonical composition zeros are reference identities, not candidate
passes or evidence against joint selection.

`PYTHONUNBUFFERED=1 make check` passes: 2918 build jobs, fifteen check files
and 241 dependency reports, including 22 for `ReturnInvariantChecks.lean`.
All 72 source hashes and three publication checksums pass, as do the 461
monomial moments, five metric determinants, five pair-invariance checks,
nine matrices, 45 Jacobians and 225 kernel pairs. The six new theorems use
only `propext`, `Classical.choice` and `Quot.sound`; no custom axiom or proof
placeholder was added. A separate exact coefficient check covers 83 ball
monomials in dimensions 1–3 and all ten CP² kernel monomials. All 90 checked
local links in the updated conjunction/defect notes resolve. Parent and
frozen manuscripts were not edited. Joint candidate exclusion remains open.

September 22, [full-conjunction attempt](../papers/no-free-parameters/full-conjunction.md):
`ConjunctiveReturn.lean` combines one analytic reproductive branch, its actual
recursive state response, the maintained norm, phase/horizontal balance and
the same represented kernel's exact return. Within the stated realization
formulas, the generated algebra's real dimension two and actual Euler/positive
return are derived without dimension, periodicity or exhaustion premises.
The fixed-measure scalar-normalization result is also propagated along the
actual history. Full intrinsic C3/C6 and geometric C7 remain open.

`PYTHONUNBUFFERED=1 make check` passes: 2919 build jobs, sixteen check files
and 251 theorem dependency reports, including ten for the new module.
The new examples check frequency two, actual Euler return, exclusion of a
real negative-square root, and a consistent analytic interface exercising
the combined theorem at every recursive event. All 72 source hashes and
three publication checksums pass, along with all 461 moment, five metric,
five pair-invariance, nine matrix, 45 Jacobian and 225 kernel-pair checks.
Only the standard mathlib axioms occur; no proof placeholder, custom axiom,
or exhaustion premise was added. The parent and frozen manuscripts were
not edited.

September 22, existential-witness proof attempt: `ReturnInvariant.lean` proves
that, for skew Q and b≠0, a kernel-pair defect exists exactly when
Q²=((a²−1)/b²)I fails. Failure on one vector is enough, without an eigenvector
assumption or detection of every additional direction. `ConjunctiveReturn`
also verifies that the established joint scalar conclusions make this same
defect zero. The unproved step is deriving an incompatible boundary/operator
equation from non-C7 and the full intrinsic construction; the criterion is
not claimed as a proof of C7 or CH² selection.

`PYTHONUNBUFFERED=1 make check` passes: 2919 build jobs, sixteen check files,
and 255 theorem dependency reports. The four new reports use only `propext`,
`Classical.choice` and `Quot.sound`. Checks cover an existential witness from
unequal squared frequencies, one nonzero vector annihilated by Q, and zero
defect from the actual recursive conjunction test. All 72 imported-file
hashes and three publication checksums pass, together with 461 monomial
moments, five metric determinants, five pair-invariance checks, nine matrices,
45 Jacobians and 225 kernel pairs. All 37 local links in the updated proof
note and Lean index resolve. No custom axiom, placeholder, or new datum
premise was added. Parent and frozen manuscripts remain unchanged.

September 22, isolated non-C7 implication: `JointResponse.kernel_defect_of_not_c7`
proves that non-exhaustion gives a kernel-pair defect in the existing
finite-channel response model. It reuses `exhaustion_of_kernel_return` by
contradiction and takes no exact-return premise. Its finite absorber and
containment of the same returned boundary response in that absorber remain
explicit hypotheses. Containment has not been derived from the full datum;
no assertion about all produced-state content is added. The example equips
the two-coordinate Hilbert space with its evaluation kernel, maps its response
into the first coordinate line, proves non-C7, and obtains a nonzero kernel
defect. This is a test of the conditional theorem, not a DRK realization.

`PYTHONUNBUFFERED=1 make check` passes: 2919 build jobs, sixteen check files,
and 256 theorem dependency reports, including 25 from `JointResponseChecks`.
The new theorem uses only the standard mathlib axioms. All 72 source hashes
and three publication checksums pass, as do 461 monomial moments, five metric
determinants, five pair-invariance checks, nine matrices, 45 Jacobians and
225 kernel pairs. All 39 local links in the updated proof note and Lean index
resolve. No custom axiom, proof placeholder, or new DRK premise was added.

September 22, candidate applicability: `higher_complex_dimension_kernel_defect`
applies the direct defect lemma to every n≥3 with response dimension n−1 and
a complex absorber line. The same return's containment remains explicit.
`ResponseData.scalar_containment_iff_c7` proves that nonzero scalar transport
satisfies containment exactly when C7 holds, so the phase transport cannot
supply the missing applicability step under non-C7. Checks compare a map into
a proper absorber with the scalar phase map on the same two-coordinate
response and evaluation kernel. The former has a defect; the latter preserves
the kernel but fails containment. This is a scope test of the conditional
lemma, not a full DRK counterexample. The candidate report retains the
separate real vertical obligations and does not declare universal selection.

`PYTHONUNBUFFERED=1 make check` passes: 2919 build jobs, sixteen check files,
and 258 theorem dependency reports, including six in `ExhaustionChecks` and
26 in `JointResponseChecks`. The two new theorems use only the standard
mathlib axioms. All 72 source hashes and three publication checksums pass,
as do the 461 moment, five metric, five pair-invariance, nine matrix,
45 Jacobian and 225 kernel-pair checks. All 50 local links checked in the
candidate report and Lean index resolve. No source manuscript, custom axiom,
or DRK requirement was changed or added.

September 22, recursive proof connection: four theorems in
`ConjunctiveReturn.lean` connect the existing non-C7 defect lemma to the actual
reproductive history. The returned kernel gives zero defect at each updated
state; a local non-C7 assumption gives a nonzero defect at that same state,
so response exhaustion follows by contradiction. The previously established
joint scalar conclusions also feed directly into this proof. The combined
result retains the complete produced-state response and its renewed admission
at the next return, where C7 holds again. No C7 proof is passed to a connector.
The existing finite-absorber, channel-containment and same-return identification
hypotheses remain explicit; unrestricted datum-to-C7 derivation is still open.

`PYTHONUNBUFFERED=1 make check` passes: 2919 build jobs, sixteen check files,
and 262 theorem dependency reports, including fifteen in
`ConjunctiveReturnChecks.lean`. The tests reuse the earlier joint recursive
proof and exercise a changing 0→1→0 state history with state-dependent Gram
transport and a sign-changing transported velocity. The four new theorems use
only `propext`, `Classical.choice` and `Quot.sound`. All 72 source hashes and
three publication checksums pass, as do 461 monomial moments, five metric
determinants, five pair-invariance checks, nine matrices, 45 Jacobians and
225 kernel pairs. All 88 local links in the five updated proof/status files
resolve. No proof placeholder or custom axiom was added; parent and frozen
manuscripts were not edited.

September 22, evaluated-return connection after the review: the recursive
scalar C7 theorem now uses the skew two-term contradiction and no longer
takes `hfinite`. `ResponseData.evaluated` constructs the absorber as T(A)
from forward preservation of the admitted boundary response. Generator
preservation supplies that forward preservation for aI+bQ, and image
membership supplies containment. The new recursive connectors retain the
scalar conclusions and exhaustion at current and next states together with
the full produced-state response and renewed admission. Identification with
the manuscript's primitive absorber remains explicit and open; angular
vanishing is not a premise. See the
[connection report](../papers/no-free-parameters/c7-evaluation-connection.md).

`PYTHONUNBUFFERED=1 make check` passes: 2919 build jobs, sixteen check files,
and 269 theorem dependency reports, including 31 in `JointResponseChecks`
and 17 in `ConjunctiveReturnChecks`. The new regression checks use a nontrivial
phase return on an arbitrary submodule without a finite-dimensional instance,
show that zero evaluation fails exhaustion on a nonzero response, and connect
the existing scalar result with evaluated exhaustion and actual response
renewal. All dependencies remain within `propext`, `Classical.choice` and
`Quot.sound`. All 72 imported-file hashes and three publication checksums
pass, as do 461 monomial moments, five metric determinants, five pair-invariance
checks, nine matrices, 45 Jacobians and 225 kernel pairs. The 120 local links
checked across the seven updated connection/review/status documents resolve.
No parent or frozen manuscript was edited, and no custom axiom or proof
placeholder was added.

September 22, primitive-absorber identification by contradiction: the new
field-generic `independent_pair_of_absorber_mismatch` and
`absorber_eq_of_single_channel` isolate the contradiction with one-channel
evaluation. The same exact skew two-term return supplies A=T(A), so every
nonzero admitted primitive absorber L is included in T(A). A mismatch then
produces two independent actual evaluated responses. `identify_evaluated_absorber`
excludes that pair under `SingleChannel T(A)` and concludes T(A)=L and C7;
`recursive_primitive_absorber_identification` connects it to the existing
joint scalar result at each produced state. No image equality or containment
in L is supplied. Single-channel evaluation is an explicit proposed C6
interpretation, not a result derived here from the full datum or the opaque
`Requirements.c6` predicate. See the
[identification proof](../papers/no-free-parameters/c7-evaluation-connection.md).

`PYTHONUNBUFFERED=1 make check` passes: 2919 build jobs, sixteen check files,
and 274 theorem dependency reports, including eight in `ExhaustionChecks`,
33 in `JointResponseChecks` and eighteen in `ConjunctiveReturnChecks`.
The tests cover the real-field identification, the recursively identified
complex response, and an interface example showing that exact kernel return
does not by itself supply the single-channel input. All proof dependencies
are among `propext`, `Classical.choice` and `Quot.sound`. All 72 imported-file
hashes and three publication checksums pass, as do 461 monomial moments,
five metric determinants, five pair-invariance checks, nine matrices,
45 Jacobians and 225 kernel pairs. All 115 checked local links in the six
updated connection, claim and review files resolve. No parent or frozen
manuscript, custom axiom, or proof placeholder was introduced or changed.

September 23, correction to the primitive-absorber identification claim:
`singleChannel_iff_eq` proves that a response containing a nonzero primitive
line is single-channel exactly when it equals that line.
`single_channel_evaluation_iff_c7` applies the established exact skew return
to prove that the later `SingleChannel T(A)` premise is equivalent to C7.
The conditional identification theorems are retained, but withdrawn as an
independent datum/C6 bridge. This correction leaves the original conditional
kernel-defect contradiction and all Euler/recursive-return results intact.
The report also distinguishes a stronger construction-and-exhaustion theorem
that could subsume C5/C6 from the current equality-only C7 definition.

`PYTHONUNBUFFERED=1 make check` passed: 2919 build jobs, sixteen check files,
and 276 theorem dependency reports, including nine in `ExhaustionChecks`
and 34 in `JointResponseChecks`. All dependencies remain among `propext`,
`Classical.choice` and `Quot.sound`. The additional interface checks show
that bare C7 permits both zero and higher-dimensional equal subspaces;
neither example is claimed to realize full DRK. All 72 imported-file hashes,
three publication checksums, 461 monomial moments, five metric determinants,
five pair-invariance checks, nine matrices, 45 Jacobians and 225 kernel pairs
passed. All 124 local links in the seven updated status documents resolve.
No parent or frozen manuscript was edited, and no custom axiom or proof
placeholder was added.


September 23, building on C7 with the Euler return: the new
`C7Euler` module constructs the complex scalar action from the already
established negative quadratic return and proves that its generated absorber
is exactly the real return algebra's orbit of the response seed. C7 on this
generated boundary gives complex rank one, and the same geometric response
count n−1 gives n=2. The existing C7 proof is reused through
`ResponseData.c7_of_return_identity` and `JointResponse.twoTerm_return_identity`;
its original hypotheses are unchanged. The recursive connector keeps the
boundary subspace, ambient RKHS, and produced-state chart separate. It retains
the existing boundary preservation, seed membership, returned-response
containment and geometric count, without adding SingleChannel or rank-one
hypotheses. See [the connected proof](../papers/no-free-parameters/c7-euler-selection.md).

`PYTHONUNBUFFERED=1 make check` passed: 2920 build jobs, seventeen check files,
and 291 theorem dependency reports. The new `C7EulerChecks` contributes
thirteen reports; the shared C7 lemmas raise `ExhaustionChecks` to ten and
`JointResponseChecks` to 35. The new checks start from a real rotation plane,
verify a proper boundary inside a larger RKHS, and feed the existing joint
recursive result into the C7-to-dimension connector. All dependencies are
among `propext`, `Classical.choice` and `Quot.sound`. All 72 imported-file
hashes, three publication checksums, 461 monomial moments, five metric
determinants, five pair-invariance checks, nine matrices, 45 Jacobians and
225 kernel pairs passed. All 138 local links checked in the eight updated
status documents resolve. No proof placeholder or custom axiom was added,
and no parent or frozen manuscript was edited.

September 23, kernel-derived geometric factorization: `KernelBoundaryResponse`
differentiates the explicit negative kernel, calculates its diagonal endpoint
response and horizontal null space, and differentiates the geometric phase
flow. At every nonzero radius in the centered C² chart it obtains explicit
real coefficients in u,Qu. The computed containment feeds the existing
`c7_of_return_identity` theorem. This is a candidate calculation; the source
does not yet identify the geometric flow with full whole-state evaluation,
so the universal DRK-to-C7 bridge remains open. C¹/C³ comparison calculations
retain their component scope, and a surviving C³ response is not declared
a kernel defect. See [the calculation](../papers/no-free-parameters/kernel-boundary-factorization.md).

`PYTHONUNBUFFERED=1 make check` passed after the final Lean changes:
2921 build jobs, eighteen check files, and 317 theorem dependency reports.
The new `KernelBoundaryResponseChecks` contributes 26 reports and tests an
actual endpoint derivative, nonzero real and phase responses, the arbitrary
radius factorization, and retained higher-dimensional geometric response.
Every dependency is among `propext`, `Classical.choice`, and `Quot.sound`;
no proof placeholder or custom axiom was introduced. All 76 source hashes
and three publication checksums passed. The four additional sources are
unchanged snapshots of working supplements, explicitly separated from the
published intake. Parent originals and previously frozen sources remain
unchanged. Exact arithmetic also passed: 461 moments, five metric determinants,
five pair-invariance checks, nine matrices, 45 Jacobians and 225 kernel pairs.
All 85 local links in the four calculation/status documents resolve.


September 30: the [kernel/state notation refactor](kernel-state-notation.md)
moves the actual successor into `ClosureProposal`, centralizes the existing
evaluator/RKHS equality in `KernelRealization`, and derives values and sections
from that shared connection. Combined recursive-return and maintained-kernel
covering results consume the interface. The generated positive-kernel
constructor proves its realization equality. Existing theorem hypotheses keep
their mathematical role.

The full `lake build Drk` passed (3,075 jobs), followed by all 23 registered
check files and 408 axiom reports. The registry was run with four workers,
using its warning-as-error, expected-report-count, standard-axiom-allowlist,
and `sorryAx` rejection rules. No previous results were reused. The new
examples exercise evolving carried content with the same kernel, section
evaluation and inner products, and the generated-RKHS constructor. Exact
source/check hashes are in
`checks/kernel-state-notation-verification.json`.

September 30, FOL 01.4 state-return clarification: the review now states
exact return of K with an admitted successor, without requiring that the
successor equal the input. The former formula compared two outputs of one
input; that functional uniqueness remains correctly labelled in Step 03.
The [dependency audit](kernel-state-notation.md#kernel-return-and-state-evolution-dependency-audit)
covers the closure, recursion, analytic uniqueness, response and conditional
idempotence results. Related review notes, claim records, the roadmap and
issue V2-028 now distinguish these statements. Mandatory `Σ′ ≠ Σ` remains
unproved for the full datum and was not inserted.

No Lean sources, theorem hypotheses, or check files changed in this
documentation correction. The completed 3,075-job build and 23-file / 408-report
axiom audit are reused after checking their source/check hashes. The corrected
PDF is regenerated with paired FOL/English lines and source links; its document
verification is recorded in `output/pdf/lean-review-guide/review-verification.json`.

September 30, proper-carriage clarification: Step 01 now records the agreed
meaning `K ⊊ Σ` and refers forward to the symmetry/metric/section results in
Steps 26–28. The discussion no longer asks for a new meaning of carriage.
The [connection note](kernel-state-notation.md#proper-carriage-and-kernel-symmetry)
and issue V2-029 distinguish the intended internal structure from the current
abstract predicate and list the actual checked geometry bridges. The state can
change under those symmetries. No Lean definition, proof or hypothesis changed;
the existing proof validation is reused with matching source/check hashes.

September 30, internal-kernel Lean connection: `KernelCarriage.lean` now
reads the maintained kernel from the whole state and connects proper carriage
to its evaluated geometry. It proves equality of kernel-comparison symmetries,
section covariance, fixed-readout invariance, and persistence through the
actual successor iterates and existing response orbit. `KernelGeometryBridge`
consumes these results in its metric and canonical CH² connections. The
structural projection agreement is explicit; no symmetry or fixed-state
hypothesis is stored in the bridge.

The concrete CH² check constructs `(K,(v,m))` with nonzero v and returns
`(K,(K,(i v,m+1)))`. Its kernel projection, predecessors, renewed admission,
recursive kernel symmetry, readout invariance and changed whole states are
checked. This is an interface realization, not a full intrinsic selection
proof. The FOL review adds Step 36 for these results without renumbering the
previous steps.

A fresh `lake build Drk` passed (3,076 jobs), and all 23 registered check files
passed with 426 axiom reports. The full audit uses warnings as errors, exact
report counts, the existing `propext` / `Classical.choice` / `Quot.sound`
allowlist, and `sorryAx` rejection. No previous check results were reused.
The source and check hashes are recorded in
[the validation record](../checks/kernel-carriage-verification.json).

September 30, closure consolidation: the review defines exact return once,
then states the four recursive-domain clauses. `recursiveClosure_iff` proves
these equivalent to the existing admitted domain and reproductive branch,
deriving definedness from forward exact reproduction. The weaker admitted
domain retains definedness for pre-branch analytic results. Output uniqueness
is shared, and generic history theorems now serve response and internal-kernel
recursion, including the CH² geometry bridge.

The fresh full `lake build Drk` passed (3,076 jobs). All 23 registered check
files passed with 428 axiom reports, using warnings as errors, exact counts,
the standard axiom allowlist and `sorryAx` rejection. The source-integrity,
candidate-family and matrix check targets also passed. The structural checks
exercise Nat-state recursion and reject forward closure for a domain that
has defined action, proper carriage and predecessors but returns a changed
kernel. Existing stationary and evolving-state tests remain active.

No previous revision's audit results were reused. The source/check hashes
and logs are recorded in [the closure validation record](../checks/closure-consolidation-verification.json).
The PDF retains its 36 review steps, with FOL lines relabelled within
Steps 01-03, paired English, resolved source references and the current
source snapshot. PDF rendering verification is recorded separately in
`output/pdf/lean-review-guide/review-verification.json`.

September 30, FOL 04.1 admission-predicate correction: the review now states
that a state is admitted exactly when it is the successor of an admitted
state, using the same predicate as Step 02. The existing Lean theorem already
uses only `D.admitted`; no independent admission set, state type or update
was supplied. Related notation in Steps 05, 27 and 33 is clarified as well.

An anonymous example in `RecursiveResponseChecks.lean` verifies this form by
rewriting with `admitted_image_eq`. The entire check file passed with warnings
as errors and all 21 existing axiom reports checked. Active Lean library hashes
and the registry are unchanged, so the previous full build and the other 22
check records are reused after hash verification. The current combined record
covers 23 check files and 428 reports; this is a targeted refresh, not a newly
run full build or full audit. See [the validation record](../checks/admission-predicate-verification.json).

September 30, Step 05 regularity connection: two theorems in
`KernelGeometryBridge.lean` derive the actual successor's derivative from
its verified local two-term output formula and pass that derivative directly
to the existing recursive admitted-variation theorem. The scalar-action
geometry theorem reuses the same proof. No library data object, structure
field, state type or datum assumption was added. The new proofs need neither
an independent differentiability input nor scalar conclusions or completeness.
The formula itself remains an explicit realization obligation.

A fresh `lake build Drk` passed (3,076 jobs). All three check files whose
local import dependencies include the changed module were recompiled with
warnings as errors: `ClosureChecks`, `SelectionChecks`, and
`KernelGeometryBridgeChecks`. All 59 axiom reports passed. The added rotation
checks calculate the derivative and retain an admitted variation at every
recursive stage without supplying `hdiff`.

The 20 unaffected check records were reused only after matching their check
hashes and verifying unchanged transitive local import hashes. The registry
change is solely the two additional bridge reports. The combined current
record covers 23 files and 430 reports; it is a fresh full build and targeted
audit, not a fresh run of every check. See
[the validation record](../checks/step05-regularity-verification.json).

September 30, kernel/metric/measure connection: the new
`KernelGeometryMeasure` module adds ten proved theorems. It consumes the
existing exact section return and whole admitted-state metric readout,
derives onto-ness from predecessors, and proves preservation of Hausdorff
measure with a fixed measurable weight read from the same kernel diagonal.
`recursive_maintained_geometry` keeps the actual orbit, internal K, exact
pair output, evaluated kernel, metric and measure in one statement. No new
state type, admission predicate, datum field or custom axiom was added.

`KernelGeometryMeasureChecks.lean` verifies a nonidentity admitted reflection
with the nonconstant density 1+x², checks the actual orbit identification,
and composes derived measure preservation with the existing no-rescaling
proof. It also proves that the constant comparison K(x,y)=1 cannot determine
the ordinary real-line metric. A fixed maintained kernel object is not thereby
being confused with a comparison function constant in its arguments.

The [proof note](../papers/no-free-parameters/kernel-metric-measure.md) records
logical statements, English explanations and all realization inputs.
Preservation of this concrete measure is proved; its identification with the
intended DRK measure and integral reproduction under it are not claimed.
The initial Lean-only update did not regenerate the PDF. The subsequent
PDF refresh is recorded below.

Full validation results are recorded in
[the validation record](../checks/kernel-metric-measure-verification.json).

The fresh `make check` run passed: 3085 build jobs,
24 check files and 440 theorem-dependency reports,
all rerun without reusing prior check results. Dependencies are limited to
`propext`, `Classical.choice` and `Quot.sound`; there are no custom axioms or
`sorryAx`. All 76 imported files and three publication checksums matched.
Exact arithmetic also passed: 461 monomial moments, five Hermitian metric
determinants, five pair-invariance checks, nine matrices, 45 Jacobians and
225 ordered kernel pairs.

September 30, PDF synchronization: `drk-lean-step-by-step-review.pdf` now
includes Step 37 on pages 45-46. It has 49 pages, 37 steps, 137 paired
FOL/English lines, 34 implementation modules and 581 indexed declarations.
The preceding 36 steps retain all their FOL statements and English readings.
The new step distinguishes exact recursive comparisons, whole-state metric
faithfulness, fixed kernel-weighted measure preservation, and the remaining
measure-identification/reproduction obligations.

The PDF embeds the current source snapshot and completed full validation
from `kernel-metric-measure-verification.json`: 24 check files and 440 theorem
reports. Source/check hashes and all six attachments were verified; all 74
internal navigation links resolve. No Lean source changed during this PDF
update, so no duplicate Lean build or audit was needed. All 49 rendered pages
were inspected in contact sheets, and pages 45-47 were inspected at full size.
No overflow, clipping or broken formulas were found. See
[the PDF verification record](../output/pdf/lean-review-guide/review-verification.json).

September 30, argument-role audit: all 581 indexed declarations in the 34
active implementation modules now have matching role comments and entries
in the [role index](lean-review-roles.md). The roles are MAIN, BRIDGE,
SUPPORT, ALTERNATIVE, DIAGNOSTIC and OPEN TARGET. They describe argumentative
use separately from formal proof status. No statement, proof, hypothesis or
existing source comment changed: removing only the new role comments recovers
the preceding active Lean sources byte for byte.

The dependency exporter inspected 988 compiled local constants and recorded
references in declaration types and bodies separately. Module imports are not
counted as theorem calls. Step 05 supports the current recursive response and
balance proof. The particular two-term derivative/iteration wrapper remains
an available helper without a named active-library consumer; that does not
make the underlying recursive-variation machinery unused.

A fresh full `make check` passed: 3,085 build jobs, all 24 check files and
440 axiom reports. Only the existing allowed axioms occurred. All imported
source checksums, 461 monomial moments, five metric determinants, five
pair-invariance tests, nine matrices, 45 Jacobians and 225 kernel pairs passed.
See [the role-audit validation record](../checks/review-role-verification.json).

The current review PDF has 50 pages. Matching labels appear on all 37 steps,
all 137 FOL/English pairs, and every cited source declaration. All existing
formulas and English readings are unchanged. The role legend is on page 3;
Step 05 is on page 11 and Step 37 is on pages 46-47. All nine attachments,
source/check hashes and 74 navigation links were verified. All 50 rendered
pages were inspected, with 13 pages also inspected at full size. There are
no LaTeX overflow warnings or observed clipping, overlap or missing glyphs.
The [PDF verification record](../output/pdf/lean-review-guide/review-verification.json)
now records this labelled revision and its fresh proof-validation provenance.

October 1, optional targets and direct-route scope: five role comments in
`JointResponse.lean` and `ConjunctiveReturn.lean` now say OPTIONAL TARGET.
Removing role comments recovers the preceding active Lean sources byte for
byte; no definition, theorem statement, hypothesis or proof changed.
The review distinguishes response retained in the produced state from the
boundary equality used in the C7 route, and actual state histories from
generated algebra orbits. Neither orbit machinery nor response-exhaustion is
a dependency of the companion direct matrix dimension theorem.

The [direct-route audit](lean-direct-route-audit.json) records compiled
declaration dependencies and existing suppliers for the frequency, quadratic,
normalized generator, Euler formula and trace balance. The direct theorem
still has its stated covariance and determinant-one flow inputs. Their
suppliers must be connected for the same represented operator; this editorial
update does not claim to have completed that connection or the full selection
proof. Five optional target interfaces do not constitute five mandatory proof
gaps.

A fresh full `make check` passed: 3,085 build jobs, 24 check files and 440 axiom
reports, with only `propext`, `Classical.choice` and `Quot.sound`. All imported
source and publication checksums matched. Exact arithmetic passed for 461
monomial moments, five metric determinants, five pair-invariance checks, nine
matrices, 45 Jacobians and 225 kernel pairs. The companion direct-route audit
also compiled successfully, with 16 allowed-axiom reports. See
[the fresh validation record](../checks/optional-target-verification.json).

The updated PDF has 51 pages, 37 steps and 137 unchanged FOL/English pairs.
The new scope explanation is on page 4; Step 34 on page 42 describes the direct
dimension route. All nine attachments, current source/check hashes and 74
internal navigation links were verified. All 51 pages were visually inspected
in six contact sheets; pages 3, 4, 7, 13, 26, 27, 31, 42 and 49 were also
inspected at full size. No clipping, overlap, missing glyphs or LaTeX overflow
warnings were found. The [PDF verification record](../output/pdf/lean-review-guide/review-verification.json)
records this revision and its fresh validation provenance.

October 1, dynamic kernel-defect review supplement: the review PDF now has
53 pages. Pages 43-44, immediately after Step 34, add seven FOL/English pairs
D.1-D.7. They record the evolving two-term family, its general horizontal
contraction, the exact CH3/CH4 Lean ratios, the analytic probe formula for
every n>2, the single-witness contradiction, the failure of global scalar
repair, and the existing algebraic dimension obstruction. The general kernel
ratio and its no-scalar consequence are explicitly labelled analytic results;
they are not claimed as new Lean theorems. The link to the datum still concerns
the same operator and representation, without a new exhaustion requirement.

All 37 step numbers and 137 prior FOL/English pairs are unchanged; the total
is now 144 pairs. No Lean source changed. The completed 24-file, 440-report
validation was reused after matching every current source and check hash.
The eight defect and sixteen dimension-companion axiom reports were compiled
successfully in the preceding review turn. Their unchanged sources and
validation provenance, together with the experiment manuscript and supplement
text, are included in the PDF's source archive. See
[the companion validation record](../output/pdf/lean-review-guide/companion-validation.json).

All nine attachments, active and companion source hashes, 39 bookmarks and
78 internal navigation links were verified. All 53 pages were rendered and
inspected in six contact sheets; pages 1, 2, 7, 43, 44 and 51 were also inspected
at full size. No clipping, overlap, missing glyphs or LaTeX warnings were found.
The [PDF verification record](../output/pdf/lean-review-guide/review-verification.json)
records this document-only revision and the reused proof-validation provenance.

October 3, coupled trace connection: `TraceReturn.lean` proves Jacobi's
determinant derivative at identity for an arbitrary full matrix curve, including
unrestricted off-diagonal coupling. The existing represented-flow supplier now
uses this calculation without horizontal sign-flip or swap inputs. Those
conditions remain in the separate dimension-dependent rate argument.

The new actual-return bridge proves trace zero by comparing the computed
derivative `trace(Q) • K` with the zero derivative supplied by an admitted
reproductive branch. It uses the datum's nonzero K and does not fix the whole
successor state. Its local formula identifying the actual return with
`det(U) • K` remains explicit. Under that formula, nonzero trace gives kernel
drift arbitrarily near the return. The common-factor Hermitian formula
`det(U) * conj(det(U)) • K` instead gives real trace zero. No unconditional
datum-to-complex-determinant or CH² uniqueness theorem is asserted.

A fresh full `make check` passed: 3,092 build jobs, all 26 check files and
463 axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
The separate supplier audit passed 26 reports and preserved all earlier route
source hashes. All 76 imported files and three publication checksums matched;
the exact arithmetic checks passed for 461 monomial moments, five metric
determinants, five pair-invariance tests, nine matrices, 45 Jacobians and
225 ordered kernel pairs. The focused trace checks also passed independently.
See [the trace-return validation record](../output/pdf/contrapositive-selection/trace-return-regression.json).
The existing review PDFs were not regenerated in this Lean update.

October 3, full selection audit after checkpoint `ff0cad6`: five additional
modules connect actual local action/Gram return, nonzero kernel evaluation,
recursive determinant cancellation, canonical boundary dimension, and a
computed single-commutator dimension bound. The combined endpoint in
`ReturnConstructionConnections` defines the represented exponential from the
existing generator and derives its frequency, quadratic, initial value and
derivative from existing scalar conclusions. Actual exact determinant return
then supplies trace balance; the computed commutator image bound and quadratic
surjectivity give dimension two, including exclusion of dimension one.

The endpoint retains the existing scalar conclusions, the supplied
representation, an admitted parameter family, the computed commutator identity,
and the actual determinant-output formula. It does not claim unconditional
DRK-to-CH² selection. The dense 4×4 diagnostic is a model of reduced matrix
conditions, not a full DRK countermodel. The existing routes and earlier review
artifacts remain unchanged apart from extending the umbrella import.

`PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=3 make check` passed: 3,097 build jobs,
33 check files and 520 axiom reports, including 57 new reports. Only
`propext`, `Classical.choice` and `Quot.sound` occurred. All 76 imported files
and three publication checksums matched. Exact arithmetic passed for 461
monomial moments, five metric determinants, five pair-invariance tests, nine
matrices, 45 Jacobians and 225 ordered kernel pairs. The checker now permits
explicit bounded parallel execution; its default remains serial.

See the [full audit PDF](../output/pdf/drk-full-selection-audit.pdf) and
[verification record](../output/pdf/full-selection-audit/verification.json).
The PDF has 10 pages and 21 logical-statement/English pairs. It records the
removed inputs, recursion and contradiction scope, alternative dimension
argument, residual construction identities, and complete module inventory.
The final PDF verification record records its visual inspection and embedded
source/validation attachments.

October 3, intrinsic determinant-line return in general dimension: three new
modules calculate the induced Hom action, signed determinant characters,
continuous diagonal stabilizer return and the common Euler determinant.
`IntrinsicDeterminantLine` derives the tangent action `lam⁻¹ A` from
`Hom(L,V/L)` coordinates and its determinant `lam^(-(n+1))` when the ambient
carrier has determinant one. A separate `lam ≠ 0` input is unnecessary.
`DeterminantLineFlow` computes the character `exp(i t (n+1) sum b)` and proves
that exact individual nonzero signed-representative return for all times is
equivalent to `sum b=0`. It also computes the inverse-character cancellation
and simultaneous Hermitian-pairing invariance in every finite dimension.

`DeterminantEulerReturn` identifies the balanced two-coordinate generator
with the existing single-commutator construction, retaining every extra
coordinate. Its common Euler return has determinant `cos(t)^(n-2)` for
`n>=2`. A quarter turn destroys every nonzero tangent determinant volume in
dimensions greater than two. Exact volume return for every time is proved
equivalent to dimension two within this calculated family. The exponential
keeps the additional coordinates fixed and has determinant one instead.
This distinction is recorded explicitly; the new results do not assert an
unconditional identification of this Euler action or individual determinant
representative with the actual maintained DRK kernel return.

The derivative observation `chi''(0)=2-n` and its local nonzero-time defect
are recorded as analytic consequences of the proved determinant formula,
not as additional Lean declarations. They explain why first-order trace
balance alone misses this common Euler defect.

The full `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=3 make check` passed:
3,100 build jobs, 36 check files and 562 axiom reports (42 new). Only
`propext`, `Classical.choice` and `Quot.sound` occurred. All 76 imported
files and three publication checksums matched. Exact arithmetic passed for
461 monomial moments, five metric determinants, five pair-invariance checks,
nine matrices, 45 Jacobians and 225 ordered kernel pairs. The three new
modules and their focused checks also passed individually with warnings
treated as errors. Earlier proof sources are preserved; the umbrella import
and check registry are extended. See the
[verification record](../checks/intrinsic-determinant-verification.json).
The earlier PDFs were not regenerated in this calculation update.

October 3, mechanical return connections and stronger commutator argument:
`IntrinsicReturnConnections` connects the existing represented exponential
to the calculated balanced common Euler return at its already derived
frequency. On that branch the existing quadratic yields dimension two and
determinant one, with no determinant-output, admitted-curve or fixed-volume
input. `CarrierIntertwiningConnections` transfers the same quadratic through
an injective real-linear carrier map and its actual intertwining identity;
it requires neither an abstract algebra representation nor exhaustion of the
whole RKHS. Real-linearity suffices, so compatibility with a separately chosen
complex structure is not added.

`QuadraticCommutatorSelection` supplies a stronger result for arbitrary
single tangent commutators. For any finite complex matrix A, the identity
`(A + trace(A) I)^2 = c I`, `c != 0`, forces A nonsingular. Otherwise the
nonzero null vector gives `c = trace(A)^2`, and `-A/(2 trace(A))` would be an
idempotent of trace `-1/2`. The proved projection trace/rank theorem excludes
that. For the computed pair block `A=uv†-vu†`, surjectivity and its existing
two-vector image bound give complex dimension at most two. The dimension-two
endpoints reuse either the represented quadratic or the same real-linear
carrier intertwining. They do not request trace balance, determinant output,
horizontal covariance or a balanced diagonal choice. Dimension exactly two
retains the candidate lower bound by two; a checked one-dimensional reduced
algebra example shows that this distinction is necessary. A further check
excludes a nonzero scalar quadratic for every single tangent commutator in
complex dimension four.

`HermitianVolumeConnections` supplies an independent actual-kernel route:
the same evaluated kernel output yields Gram congruence, which fixes
`conj(det U) det U`. The common Euler defect violates this modulus condition,
so no identification of K with an oriented complex volume is needed. Its
actual-event and future-defect endpoints use the existing admitted branch
and recursion. The actual evaluated action formula and nondegenerate Gram
evaluation remain explicit construction data.

The remaining construction equation on the strongest route identifies the
same Q, through the actual injective carrier map, with one computed tangent
commutator. The audit did not find an existing supplier of that identity in
the abstract closure, carriage, kernel-realization or canonical Hom modules.
The new results therefore strengthen and connect the construction-specific
selection proof; they do not assert unconditional full DRK-to-CH2 selection.

The full `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
3,104 build jobs, 40 check files and 583 axiom reports (21 new). Only
`propext`, `Classical.choice` and `Quot.sound` occurred. All 76 imported
files and three publication checksums matched. Exact arithmetic passed for
461 monomial moments, five metric determinants, five pair-invariance checks,
nine matrices, 45 Jacobians and 225 ordered kernel pairs. The four new
modules and their focused checks also passed individually. Earlier Lean
proof sources and checks are unchanged; the umbrella import and check
registry are extended. See the
[verification record](../checks/return-connections-verification.json) and
[complete regression log](../checks/return-connections-make-check.log).
The earlier PDFs were not regenerated in this Lean update.

October 3, the three kernel-jet construction steps:
`KernelJetCarrier` differentiates both fixed chart kernels pointwise and
proves that their common first-jet map is real-linear and injective for a
nonzero exponent. `KernelSectionTransport` calculates section and jet
transport from the Hermitian coordinate pairing. It retains the raw line
character and proves its cancellation in the induced relative Hom action.
`KernelJetGenerator` differentiates the explicit matrix-exponential flow,
proving the carrier intertwining rather than assuming it. It also derives
skewness for the single tangent commutator, exact geometric kernel
invariance, the two determinant-character derivatives, the raw weighted
jet derivative and the relative determinant-line jet derivative.

The existing dimension theorem is connected using only a quadratic on the
complete first-jet carrier. No independent carrier/injectivity/intertwining
or full-section quadratic is requested by this new endpoint. It remains a
construction-specific implication: selection of the actual single-bracket
DRK flow and the same-carrier quadratic are not derived here. The explicit
constant origin section rules out a nonzero scalar quadratic on the entire
unweighted geometric section action; it is a scope check, not a full DRK
counterexample. Tests cover the balanced CH2 quadratic, arbitrary single
commutators in dimensions three and four, off-diagonal unitary transport,
retained nontrivial phase and a nonunitary dilation defect.

`KernelJetTransport` ports and generalizes the non-arithmetic derivative/core
lemmas from the parent RH formalization, retaining source attribution but
using only Mathlib imports. Derivative membership and inherited transport
are proved recursively. Its weakest generator theorem is vectorwise and
does not assume a bounded full-section generator. No Selberg or classical
RH theorem is added as an axiom or used as a hypothesis.

The full `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
3,108 build jobs, 44 check files and 619 axiom reports (36 new). Only
`propext`, `Classical.choice` and `Quot.sound` occurred. Source verification
matched 76 imported files and all three publication checksums. Exact
arithmetic passed for 461 monomial moments, five metric determinants,
five pair-invariance checks, nine matrices, 45 Jacobians and 225 ordered
kernel pairs. Earlier Lean proof sources and checks remain unchanged;
the two umbrella imports and check registry are extended. See the
[verification record](../checks/kernel-jet-verification.json) and
[complete regression log](../checks/kernel-jet-make-check.log).
The existing PDFs were not regenerated in this Lean update.

October 3, backwards reconstruction from the proposed return:
`KernelReturnRigidity` derives `RᴴR=I` from exact equality of either explicit
chart kernel near the origin. `BackwardReturnSelection` derives the
quadratic on the complete matrix and every first kernel jet from a
nontrivial real two-term return `R=aI+bQ`. When Q is the calculated nonzero
single tangent commutator, this selects dimension two within `n≥2`.
The first-jet endpoint identifies R from its common return formula by
injectivity. The higher-dimensional defect theorem supplies a witness in
every neighborhood of the origin. Metric preservation and the carrier
quadratic are conclusions on this route; the actual common two-term,
single-bracket DRK construction is still the explicit working hypothesis.

The new diagnostic uses a genuinely off-diagonal CH3 single bracket. Its
exponential preserves the entire kernel, while its proposed two-term
quarter return changes the explicit diagonal kernel value from `256/81`
to `1`. This distinguishes those two operations; it is not a full DRK
counterexample. Tests also cover the balanced CH2 positive branch, local
kernel return, a dilation defect, and the excluded trivial-return cases.

The full `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
3,110 build jobs, 47 check files and 643 axiom reports (24 new). Only the
permitted standard axioms occurred. All 76 imported source hashes and three
publication checksums matched; the existing exact ball and matrix tests
passed. Earlier proof sources and check files remain unchanged. The new
modules, umbrella imports, registry and review notes are the additions.
See the [verification record](../checks/backward-return-verification.json)
and [full regression log](../checks/backward-return-make-check.log).
No PDF was regenerated for this follow-up.

October 3, recovery of the full intrinsic generator:
`ReturnReconstruction` computes the Hermitian and skew-Hermitian parts of
the same return matrix. `IntrinsicGeneratorRecovery` inverts
`Q=A+trace(A)I` without dropping the trace contribution. It recovers `bA`
from a specified real two-term return and proves an equivalence between
that return formula and identities of its calculated parts. The original
pair remains connected: multiplying the first vector by real b gives the
recovered block. A nonbalanced concrete example has `A=diag(i,0)` and
`Q=diag(2i,i)`, and checks that recovery returns A and that `trace(Q)=3i`.

`IntrinsicTraceBalance` derives dimension two, both zero traces, equality
of Q with A, and determinant one for the same nontrivial exact two-term
kernel return, within complex dimensions at least two. The dimension
theorem retains the full trace correction; the Fin 2 characteristic
identity and single-pair scalar obstruction then force trace cancellation.
No trace-zero or determinant-one premise is added. These are consequences
of the specified actual-return formula, whose derivation from the complete
DRK operation remains open. An endpoint's skew part is not identified with
the infinitesimal generator of an unspecified flow.

`CommonPhaseReturn` separately wires the earlier geometric phase formula to
the actual first jets. `CentralBracketObstruction` proves that its nonzero
central generator cannot be one full intrinsic pair generator in dimension
at least two. This support calculation does not replace the full generator
used by the selection argument and is not a counterexample to the full DRK
datum. The old proof sources and check files remain intact.

The user's recursive follow-up is connected in `IntrinsicGeneratorRecursion`:
the current pair supplies its full Q; its computed flow transports that pair;
recomputing Q returns the identical matrix, including its trace correction.
The update has forward/backward steps, composes at added times, and iterates
at accumulated time. The complete canonical kernel returns at each step
and along the accumulated transport. Fifteen focused axiom reports cover
these identities. No equality to the complete DRK state-to-pair operation
is asserted merely by defining the geometric update.

Five focused diagnostic reports test the full dense CH3 generator
`Q=iI+(i/3)J`, where J is the all-ones matrix. Its trace is 4i, every
off-diagonal entry is nonzero, and its explicit left inverse proves
injectivity. Its flow preserves the complete kernel and recursively
regenerates Q, but has no nontrivial real two-term event. The earlier
recursive theorem's `hgram` already contains the two-term formula; its Euler
supplier depends on the resulting quadratic. These checks identify that
logical dependency without claiming a complete DRK counterexample.

Validation passed in two stages. The full
`PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` run covered 52 check
files and 688 theorem reports, the 76 imported sources, three publication
checksums, and all existing exact ball and matrix regressions. The recursive
follow-up, added while that run was in progress, passed its two focused
check files with 20 further reports and warnings treated as errors. A final
`lake build` passed with all six new modules imported (3,116 jobs).
Together these cover all 54 currently registered check files and 708
reports, using only the permitted standard axioms. No older proof source
or older check file changed between the stages. The source-hash comparison
and exact validation stages are recorded in
[intrinsic-recovery-verification.json](../checks/intrinsic-recovery-verification.json),
with the [regression log](../checks/intrinsic-recovery-make-check.log),
[recursive check output](../checks/intrinsic-recursion-focused.log), and
[final build log](../checks/intrinsic-recursion-build.log). No PDF was
regenerated for this update.

October 4, one actual defect and dimension selection:
`RecursiveDefectSelection` connects one unequal kernel readout to the exact
output of the actual state-to-pair action. One future mismatch excludes
admission of the original state by the existing recursive history theorem.
Branch exclusion obtains an admitted state from branch nonemptiness, and
allows the defect readout to vary with that state and event. It requires no
injectivity of the evaluator and no equality between input and successor.

The higher-dimensional endpoint now consumes the existing local defect
witness and an evaluated-output calculation on a small ball at just one
actual future event. It concludes dimension two among candidates n≥2 by
contradiction at that single witness. The quarter-return specialization
derives nonzero Q from exactness; it does not request a separate nonzero
response premise. No whole-state matrix-action equality, determinant
condition, trace condition, or response-exhaustion premise is added.

This is a proved connection, not unconditional selection from the datum:
the actual output's local evaluation formula remains an explicit input.
Independent audits of v2, the parent formalization and v2-claude found no
supplier without the old `hgram`/quadratic dependency. The checks instantiate
the CH2 endpoint with a changing successor, distinguish an unadmitted bad
input from a reproductive branch, and reject vacuous empty-domain branches.
These test constructions are structural consistency checks, not new claims
of fully intrinsic DRK realizations.

The complete `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` run
passed with 3,117 build jobs, all 55 registered Lean check files and 717
theorem reports, including the nine new reports. Only the permitted
standard axioms occur. The run also verified 76 imported files, all three
publication checksums, 461 monomial moments, five Hermitian metric
determinants, five pair-invariance checks, nine matrices, 45 Jacobians and
225 ordered kernel pairs. The prior 128 unchanged source hashes and the
four updated integration/review files are recorded in
[recursive-defect-verification.json](../checks/recursive-defect-verification.json),
alongside the [complete log](../checks/recursive-defect-make-check.log).
No older Lean proof or check file changed, and no PDF was regenerated.
