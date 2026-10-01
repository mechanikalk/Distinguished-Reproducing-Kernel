# Assumption ledger and module inventory

**September 30 clarification:** exact return is `T_K(Σ) = (K, Σ′)`;
it does not require `Σ′ = Σ`. Nor is `Σ′ ≠ Σ` assumed. Same-input output
uniqueness, setwise admission closure and zero kernel variation must not be
read as freezing the state. Fixed-state results are conditional on idempotence.
See the [dependency audit](kernel-state-notation.md#kernel-return-and-state-evolution-dependency-audit).

Companion to the [review summary](lean-state-review-2026-09-22.md). Updated after the author's request to connect C7: the no-finiteness lemmas are integrated and the evaluated-image route is included. It proposes no new DRK clauses.

“Used” means the input contributes to the inspected proof or one of its supporting theorems. It does not establish that the input is logically minimal: another proof can sometimes remove it. Standard Lean axioms are separate from all the mathematical inputs below.

## 1. Structural and analytic inputs

| Input | Where it enters / is used | Existing replacement or connection | Assessment |
| --- | --- | --- | --- |
| `ClosureProposal.kernel`, nonzero kernel, action and proper carriage | [Closure](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean) defines these fields. Carriage is used in carriage conclusions; exact output uses the action. | The action is not constructed from K in this structure. Giving an arbitrary action a kernel label is not that construction. | Structural interface; not yet a complete intrinsic-datum definition. |
| `AdmittedDomain.wellDefined`, `carries`, `prior` | Technical output existence, proper carriage and predecessor histories. `prior` is used for prior closure and image/fixed-point results. | Future closure comes from the reproductive branch, not from predecessor admission alone. | Intended structural requirements are visible and used in their respective results. |
| `ReproductiveBranch.continues` | Supplies exact next output and renewed admission in `orbit_output` and `orbit_admitted`. | The stationarity converse can construct a branch with an exact anchor, connected open domain and renewed admission. Those are supplied hypotheses of that converse. | Assuming a branch to prove its necessary consequences is legitimate; existence of a full intrinsic branch is a separate endpoint. |
| `ReproductiveBranch.nonempty` | Makes a branch nonvacuous. | For a particular orbit, an explicit admitted initial state already supplies nonemptiness. Forward orbit proofs use `continues`, not the separate nonempty field. | Part of the branch contract; no independent selection force in those orbit proofs. |
| `Analytic.Realizes` (`hanalytic`) | Equates the supplied presentation limits with the same partial action. Used to obtain the stable-pair conclusion. | Existing `response_eq_of_stable_presentations` connects a verified local limit formula to the actual derivative. | The existence and intrinsic choice of presentations remain supplied. The scalar/C7 proof does not derive them. |
| Positive complex K / complex RKHS instances | Supply positivity, Hilbert completion, dense kernel sections and adjoints. | `RKHS.OfKernel` and `generated_counting_representation` construct the Hilbert space and an integral representation from a positive complex K. | An analytic representation input. The current complex-RKHS route does not, by itself, select the complex field from unrestricted alternatives. |
| An isometric embedding into a supplied L² space | Used by `Analytic.integral_returns_kernel`. | `KernelRepresentation.generated_counting_representation` avoids supplying this embedding for an existence-of-integral result. | Superseded for that auxiliary existence result; identifying the prescribed point/state measure remains separate. |
| Differentiability of the actual update (`hdiff`) | Makes `fderiv` the genuine response; used in derivative composition and transported admission. | `KernelGeometryBridge.actual_hasFDerivAt_of_twoTerm_action` derives it from the verified local two-term output formula. `admitted_variation_iterate_of_twoTerm_action` passes that calculated derivative directly into the existing recursive transport, without a separate `hdiff`, scalar-conclusion or metric input. | Derived for this verified formula; not an independent datum requirement. Justifying that formula for the intended realization remains an obligation. The generic recursive theorem still accepts a differentiability proof for other realizations. |
| Ambient open admission (`hopen`) | Used by older full ambient-derivative/gradient results. | `ProducedResponse` and `RecursiveResponse` use actual admitted curves and do not need open admission for their conclusions. | Not needed for recursive directional balance and retained pair response. A full ambient derivative remains a stronger statement. |

## 2. Inputs to the combined scalar and response argument

The source is [ConjunctiveReturn.joint_recursive_consequences](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean).

| Input | Actual use | Can an existing proof supply it? |
| --- | --- | --- |
| `kernelValue`, `hmaintained` | Identify the proposal's maintained K with the RKHS kernel. | Straightforward for an already verified RKHS realization. The generic proposal does not specify one. |
| `hgram` | Identifies the **actual returned kernel** with the Gram kernel of the same two-term transport. This turns structural exact output into analytic exact return. | `gram_return_of_transition` does this for a specified common Gram/state action. Its action formula must first be verified; it is not automatically available for arbitrary `kernelValue`, state chart and transport. |
| `hmetric` on whole-state local distances | Used by `transport_norm` to return the state-norm conclusion. It does not enter `scalar_consequences_of_joint_return`. | Kernel transport norm preservation is already proved. `response_metric_of_gram_action` links it to the actual state response for its explicit common action. The main theorem's independent state space F is not yet identified with that special case. |
| `hformula` linking actual return to `joint(horizontal,phase)` | Gives a constant return constraint on admitted states. | No generic theorem can infer an arbitrary decomposition; the chosen construction must provide its formula. It is not a new independent DRK necessity. |
| `hH`, `hV`, `hJoint` | Chain rule for the same joint return; yields the balanced sum. | Can be calculated from concrete formulas. They are supplied derivatives in the generic theorem. |
| `hv`, an actual admitted variation | Supports all recursive differentiated constraints. | Its iterates are proved admitted; no new admission hypothesis is needed for each step. Existence of the initial nonzero physical variation still depends on the realization. |
| `hidentify` | Identifies the selected horizontal derivative along that transported variation with `Q u`. | Currently supplied at every orbit point. It does not identify the complete boundary-response space or all responses with that one vector. |
| `hphase` | Requires the phase **contribution** `dJoint(0,dV(w))` to be nonzero at every orbit point. Together with balance it yields `Q u≠0`. | A nonzero section-phase tangent is already proved. Showing its image under this same `dJoint` is nonzero remains a bridge; a nonzero tangent can have zero image. |
| `U`, `hzero`, `hderiv`, `hflow` | A kernel-preserving family through I with derivative Q gives `Q*=-Q`. | Skewness need not be separately assumed downstream. The input only specifies the derivative at zero and local kernel preservation; it does not assert a global equality `U(t)=exp(tQ)` or a group law for U. The Euler conclusion concerns the algebra exponential of Q. |
| Two-term form `aI+bQ`, with `hb : b≠0` | Exact return then forces Q's quadratic relation. `hb` is used when dividing by `b²`. | No theorem here derives that every intrinsic return has this form or that a suitable nontrivial event has `b≠0`. The latter is needed for this derivation, not for every later return or the new two-term exhaustion lemma. |
| Nonzero `Q u` | Used to obtain a strictly positive frequency and a nontrivial generated algebra. | Already derived from the supplied nonzero phase contribution and balance. Do not add it again as an independent requirement in that connected route. |
| `hquad`, scalar-algebra dimension, positive period | Older classification results take them as inputs. | The newer invariant/conjunction derives quadratic closure, generated algebra dimension and Euler/positive return. |
| Fixed measure `μ`, integrability and `ReproducesWith μ K` | Used by the separate normalization result; the algebraic scaling proof uses the exact integral equality component. Integrability is part of the well-posed reproduction predicate. | Basis-indexed representation proves an auxiliary integral exists. It does not identify μ with the source's maintained geometric/whole-state measure. |

The maintained measure is not secretly present among the conjunction theorem's parameters.
The September 30 [kernel/metric/measure bridge](../papers/no-free-parameters/kernel-metric-measure.md)
now performs an explicit combination for a fixed diagonal-weighted Hausdorff
measure of the existing kernel-determined whole-state metric. Exact comparisons
and admitted predecessors derive measure preservation at every actual return;
`scale_eq_one_after_measure_transport` connects this to the fixed-measure
normalization theorem. Identifying this prescription with the intended DRK
measure and proving analytic reproduction under it remain explicit obligations.
No general measure-preservation premise was added to the datum.

## 3. C7 dependency audit

| Current declaration / input | Used? | Disposition |
| --- | --- | --- |
| `kernel_defect_zero_at_recursive_return` | Uses actual orbit output, the same-return Gram identity and maintained-kernel identification. | Zero defect is derived, not assumed. |
| `c7_at_every_recursive_return` | Uses the preceding zero-defect theorem and `kernel_defect_of_not_c7`. | C7 is proved by contradiction at every actual updated state. |
| `hfinite` in the older generic defect theorem | Yes: finite-dimensional injectivity/dimension comparison yields exhaustion. | Retain its scope for arbitrary T. It is removable on the stronger skew two-term route. |
| Former `hfinite` in `recursive_scalar_conclusions_with_c7` | Removed. The wrapper now calls `kernel_defect_of_not_c7_twoTerm` with `(hscalar n).1`. | No finite-dimensional hypothesis on this route. |
| `hchannel : T(admitted) ⊆ absorber` | Yes in both old and new defect theorems. It puts the returned response in the absorber. | It has not been removed by the no-finiteness proof. Trace its intrinsic source separately. |
| `ResponseData.absorber_le` | Yes: the absorber is already within the admitted response. In the new proof it lets containment be applied to `Tv`. | Must hold for the same boundary-response objects. |
| `ResponseData.admitted` / `absorber` | Supplied complex subspaces; C7 identifies them. | These are not definitionally the admitted state predicate or the actual produced-response set. A boundary identification is still needed. |
| `ResponseData.evaluated A T hstable` | Constructs admitted=A and absorber=T(A); `hstable` proves T(A)⊆A. | C7 is not part of the definition. Zero evaluation on nonzero A fails it. |
| `twoTerm_preserves` / boundary generator preservation | Q(A)⊆A implies T(A)⊆A for T=aI+bQ. | Symmetry preservation remains an explicit geometric input, required only along the history by the recursive connectors. No angular vanishing is used. |
| `evaluated_mem` / `evaluated_response_c7` | Image membership discharges containment; skewness and exact reproduction give exhaustion. | No independent absorber, containment or finite-dimensional input on this constructed-image route. Identifying the image with the primitive absorber remains open. |
| `recursive_evaluated_c7_and_renewed_response` | Uses scalar conclusions and generator preservation at n and n+1, plus actual response renewal. | Retains the complete Σ′ variation. It does not infer next-event geometry from the preceding C7 or identify the boundary with all state content. |
| `hne` in `identify_evaluated_absorber` | Selects one nonzero vector in the specified primitive absorber. | Explicit nonzero part of the intended C5 realization; no rank bound is supplied. |
| `hsingle : SingleChannel T(A)` | Excludes the independent pair produced by assuming T(A)≠L. | September 23 correction: withdrawn as an independent C6 bridge. For a nonzero primitive line and the established exact skew return, `single_channel_evaluation_iff_c7` proves this premise equivalent to C7. It is stronger than single-channel absorption of L itself. |
| `absorber_mismatch_has_independent_evaluations` | Exact skew return gives A=T(A), hence L⊆T(A); mismatch produces independent returned responses with admitted preimages. | A witness to failure of single-channel evaluation, not an assertion that every transverse direction causes a kernel defect. |
| `recursive_primitive_absorber_identification` | Calls the conditional identification contradiction using the existing scalar conclusions at each produced state. | Valid implication only. For a nonzero primitive line the single-channel input already has the strength of C7; repeating the implication along the orbit does not derive that input. |
| `recursive_c7_and_renewed_response` | Uses C7 at n and n+1 and the actual recursive pair-response theorem. | Correctly packages both. It does not derive the n+1 construction/containment hypotheses from C7 at n. Those hypotheses are quantified over all admitted states. |
| An explicit C7 input | Absent from the contradiction connectors. `¬C7` appears only as the local contradiction assumption. | Preserve this proved status. |
| Dimension, Euler and nonzero-response components of `ScalarConclusions` | Retained in the scalar wrapper's combined output. Its zero-defect calculation uses only skewness, the quadratic identity and the coefficient invariant. | No additional use of these other components is required to validate the contradiction. Their presence in the output should not be described as a new exhaustion mechanism. |
| `hcomplexLine`, `hresponseCount` in `dimension_two` | Yes: after exhaustion, line dimension and count imply `n−1=1`. | The geometric application needs these identifications, or must use the alternative cyclic-module route to derive the line. |

Containment should not be waved away as a technicality, nor asserted to be an additional DRK clause. For nonzero scalar transport, [scalar_containment_iff_c7](../Drk/Papers/NoFreeParameters/Exhaustion.lean) proves that it is equivalent to exhaustion. This identifies where the mathematical content lies for that transport. A separate intrinsic construction can still prove the containment; deriving it by first assuming the C7 conclusion would be circular.

Conversely, the new two-term lemma genuinely removes the **finite-dimensional** premise. It would be inaccurate to describe that route as still requiring finite-dimensional absorption.

## 4. Optional routes and assumptions we need not carry forward

| Route | Its supplied input | Review result |
| --- | --- | --- |
| Scalar-defect/Riesz line | A nonzero scalar functional on a real Hilbert response space. | Constructs a real line and canonical correction. Optional; not a necessity imposed on DRK. The actual returned K derivative is zero, so it cannot simply be substituted for this nonzero functional. |
| Legacy angular elimination | Frame-independent residues have zero angular part. | Not a premise of the active mixed-return/C7 connectors. The author rejects separate angular vanishing as a required step: trace the combined evaluated balance and exact return instead. |
| Norm-preserving scalar correction | The correction retains the entire admitted response norm. | Gives exhaustion in that construction. Matching the correction to the actual boundary response remains an input. |
| State-increment containment | Actual increments lie in a specified closed/finite channel. | Gives derivative containment. Useful if independently verified; should not be imposed on all Σ′ content. |
| Future detection | Every off-channel admitted variation fails some later verified constraint. | Existing code proves this criterion is equivalent to cyclicity under the other hypotheses. It is not an independent derivation of cyclicity until the detection calculation is supplied. |
| Earlier quadratic classification | Algebra dimension two and a positive period. | Valid theorem, but newer return results supply these conclusions in their own generated algebra. Type/action identifications are needed to reuse them across the older abstract-algebra API. |
| Eigenmode argument | An actual eigenvector and eigenvalue. | Consequence of the operator invariant; not needed to obtain a defect witness. |
| Determinant test | The real cyclic matrix `[[a,-ω²b],[b,a]]`. | Its determinant is the same invariant. This is not a theorem that determinant one for an arbitrary transformation matrix suffices for exact DRK reproduction. |
| Candidate examples | Chosen normalizations, trial pairings or supplied boundary models. | Useful calculation checks, not complete DRK realizations or counterexamples. A nonzero defect from the actual candidate return would suffice for exclusion. |

## 5. Entire active module inventory

The original 25 implementation modules and the September 23 `C7Euler` addition are listed here. This inventory separates mathematical results from interfaces, tests and bridges; it does not count a name or a compiled wrapper as a new geometric conclusion.

| Module | What it supplies / remaining input |
| --- | --- |
| [C7Euler](../Drk/Papers/NoFreeParameters/C7Euler.lean) | Builds on C7 for the calculated return-generated absorber: derives the complex action and response rank one, then n=2 from the geometric n−1 count. A connector uses the existing C7 proof with its unchanged same-return containment obligation. The count is in the induced complex structure; no SingleChannel or complex-rank premise is supplied. |
| [Closure](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean) | Structural proposal/admission/branch interface; exact-output and proper-carriage consequences. Intrinsic generation is not a field or theorem here. |
| [History](../Drk/Papers/DistinguishedReproducingKernel/History.lean) | Finite prior and future chains from predecessor and continuation hypotheses. |
| [Analytic](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean) | Common-limit uniqueness/obstructions, action-realization interface, conditional L² reproduction. |
| [KernelRepresentation](../Drk/Papers/DistinguishedReproducingKernel/KernelRepresentation.lean) | Positive-kernel Hilbert-basis counting integral and basis independence. |
| [PointMeasureObstruction](../Drk/Papers/DistinguishedReproducingKernel/PointMeasureObstruction.lean) | Positive two-point kernel without a reproducing scalar point measure. An obstruction to that representation inference, not a full DRK counterexample. |
| [FixedMeasure](../Drk/Papers/DistinguishedReproducingKernel/FixedMeasure.lean) | Same-measure scalar-normalization rigidity. |
| [PhaseResponse](../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean) | Nonzero section phase, real phase-line rank and equivariance under complex isometries. |
| [KernelTransport](../Drk/Papers/DistinguishedReproducingKernel/KernelTransport.lean) | Exact Gram return implies `T*T=I`, metric and norm preservation. |
| [ReturnInvariant](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean) | Skewness, mixed/quadratic return invariant, defect witnesses, composition, eigenmode and cyclic-matrix determinant identities. |
| [WholeStateResponse](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean) | Actual update derivative, metric consequences, optional increment-channel criterion, common Gram-action links. |
| [ReturnBalance](../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean) | Zero return derivative/gradient, joint cancellation, anchored connected-chart converse. |
| [RecursiveResponse](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean) | Actual recursive orbit/derivative, admitted curves, recursive balance and optional future-detection exhaustion. |
| [SectionRecursion](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean) | Idempotent section-action calculation: admitted states/variations fixed; actual recursive constraints calculated. |
| [ProducedResponse](../Drk/Papers/DistinguishedReproducingKernel/ProducedResponse.lean) | Entire pair-response set equals `(0, actual Σ′ response)`; renewed admission through recursion. |
| [BoundaryTest](../Drk/Papers/NoFreeParameters/BoundaryTest.lean) | Heisenberg center/contact tests in arbitrary horizontal complex dimension. No full intrinsic branch constructed. |
| [BallNormalization](../Drk/Papers/NoFreeParameters/BallNormalization.lean) | One-dimensional radial integral normalization and divergent raw-volume cutoffs. Full ball-coordinate reduction remains separate. |
| [Exhaustion](../Drk/Papers/NoFreeParameters/Exhaustion.lean) | Response C7 definition, scalar-containment equivalence, conditional dimension-two consequence. |
| [ScalarResponse](../Drk/Papers/NoFreeParameters/ScalarResponse.lean) | Optional Riesz line/correction route and its metric exhaustion criterion. |
| [JointResponse](../Drk/Papers/NoFreeParameters/JointResponse.lean) | Abstract requirement bookkeeping; response preservation/exhaustion; non-C7 defect; new two-term versions without finiteness. |
| [QuadraticReturn](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean) | Classification of a generated two-dimensional periodic real algebra as complex. |
| [QuadraticEuler](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean) | Euler identities, least period and complex line from a nonzero cyclic module. |
| [MetricReturn](../Drk/Papers/NoFreeParameters/MetricReturn.lean) | Derives periodicity using nonzero response and metric; optional state-increment route to cyclicity. |
| [RecursiveJoint](../Drk/Papers/NoFreeParameters/RecursiveJoint.lean) | Joins older scalar results with recursive future detection; audits detection's equivalence to cyclicity. |
| [ResponseGap](../Drk/Papers/NoFreeParameters/ResponseGap.lean) | A whole-state example retaining extra Σ′ response under balanced recursion. Does not identify that extra content with C7's boundary response or construct a CH³ DRK counterexample. |
| [ConjunctiveReturn](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean) | New scalar/Euler consequences, actual recursive conjunction, C7 contradiction connections and separate same-measure normalization. |

The aggregate files are `Drk.lean`, `Drk.Papers.DistinguishedReproducingKernel` and `Drk.Papers.NoFreeParameters`.

## 6. C1–C7 labels against the current code

| Label | Current result | What still needs identification or connection |
| --- | --- | --- |
| C1 | Exact pair output, proper carriage on both sides and renewed admission are represented and used in the structural/recursive proofs. | Intrinsic realization of the structure; the older strict-growth clause differs from current DRK and is not silently included. |
| C2 | Exact K output excludes drift; exact Gram return and zero defect are connected to the same output. Same-measure normalization rigidity is separately proved. | Candidate-specific Gram/integral formula and maintained-measure identification. |
| C3 | The same-proposal interfaces prevent changing the action mid-proof. | There is no concrete active definition/theorem yet expressing how K intrinsically generates that action, domain and boundary data. Sharing a parameter is not itself a proof of this source clause. |
| C4 | Common-limit obstructions, conditional L² reproduction and generated basis-integral reproduction are proved. | Integral well-posedness for the intended whole-state action with its prescribed measure. Generic analytic stability is not automatically that integral theorem. |
| C5 | Nonzero complex K supplies a nonzero section-phase tangent and a real line. Supplied nonzero joint phase contribution forces nonzero horizontal response. | Identify these with the actual first boundary absorber/contributions. |
| C6 | Section-phase equivariance, Riesz-line invariance for a preserving scalar functional, and Heisenberg-center invariance are proved in their respective models. | Identify the intrinsic absorber and its actual symmetries; no theorem yet equates all these constructions or establishes the full no-external-projection clause. |
| C7 | Response exhaustion is proved by contradiction, including at every actual recursive return. A skew two-term version removes finite-dimensionality. | Discharge/reuse its upstream construction inputs and identify that response exhaustion with the paper's boundary objects; then apply the existing geometric dimension result. |

These are implementation statuses, not a claim that the source clauses must be logically independent. Existing dependencies and redundancies should be used.

## 7. Definitions and packaging that must not be mistaken for discharged obligations

- `JointResponse.Requirements` stores arbitrary predicates named C1–C7. No concrete full-datum instantiation was found in the active code. `necessity_iff_each`, `from_datum` and `failure_excludes_datum` are valid logical bookkeeping; they require the corresponding necessity proof as an argument.
- `ConjunctiveReturn.C7FromFullConjunction` is a proposition defining the requested general endpoint. Declaring that proposition is not an inhabitant of it.
- `ScalarConclusions` is a genuine bundle of derived results when supplied by `scalar_consequences_of_joint_return` or `joint_recursive_consequences`. If another caller simply supplies it as a parameter, that caller has a conditional theorem until it connects the supplier.
- The latest check file does connect `joint_recursive_consequences` through `joint_test` to the C7 wrapper. It also tests a changing state history. Its response model has `admitted = absorber = ⊤`; those examples exercise theorem interfaces and recursion, not intrinsic geometric selection.
- Real section-phase lines, Riesz absorber lines, Heisenberg vertical centers, complex absorber subspaces and cyclic horizontal modules each have useful proofs. Matching their intended roles is an explicit task; similar names do not identify their types or actions.
- The imported algebraic `Stage4FPLBoundaryBridge → Stage5SourceTheoremTarget → Stage6SourceCertificatePacket` chain has legacy selection/source dependencies. The later target catalogues include propositions whose evidence is a constructor saying a named law belongs to the catalogue. Neither a supplied source package nor such a catalogue entry is an upstream proof that the datum selects CH².

This review checks the active definitions, theorem statements and principal proof dependencies. It does not claim a global theorem that every retained assumption is logically necessary, or a line-by-line revalidation of the 57,979-line frozen algebraic archive.
