# Lean state review — September 22, 2026

**Current role audit:** see [the labelled declaration and step index](lean-review-roles.md).
It records compiled uses and separates supporting machinery from central
results, available bridges, alternatives, diagnostics and optional target bookkeeping.

**September 30 clarification:** exact return is `T_K(Σ) = (K, Σ′)`;
it does not require `Σ′ = Σ`. Nor is `Σ′ ≠ Σ` assumed. Same-input output
uniqueness, setwise admission closure and zero kernel variation must not be
read as freezing the state. Fixed-state results are conditional on idempotence.
See the [dependency audit](kernel-state-notation.md#kernel-return-and-state-evolution-dependency-audit).

This review was prepared during the discussion pause. At the author's subsequent request to connect C7, proof work resumed: the no-finiteness lemmas are now integrated, and an evaluated-image absorber construction has been added. The updates are distinguished below; see the [current connection report](../papers/no-free-parameters/c7-evaluation-connection.md).

## Current assessment

**C7 has a checked proof by contradiction in Lean.** The task is to account for its upstream inputs and connect it to the intended datum and geometry. We should preserve the proof and stop repeatedly describing the contradiction step itself as missing.

There is also substantial proved material before C7: exact recursive pair return, retained response in Σ′, renewed admission, stationary kernel return, coupled response balance, the return invariant, quadratic closure, a two-dimensional generated real scalar algebra, and Euler/positive return.

The development currently contains several routes to similar results. Some older assumptions are no longer needed by the newer route. Other inputs identify the mathematical objects on which the proofs act; those identifications are not automatically supplied by putting the results in one conjunction.

The main findings are:

1. **The C7 contradiction is proved and connected to every actual recursive return.** C7 is its conclusion, not a supplied C7 proof.
2. **Finite-dimensional absorption has been removed from the established skew two-term recursive route.** The wrapper now calls the stronger defect lemma using the skewness already present in its scalar conclusions.
3. **Containment and finiteness are different inputs.** The specified-absorber theorem retains containment. The evaluated-image route constructs containment. The subsequent single-channel identification attempt is withdrawn as a datum bridge: with a nonzero primitive line, single-channel evaluation is equivalent to C7, as the September 23 premise audit proves.
4. **Some inputs to the “full conjunction” support parallel conclusions rather than the C7 argument.** For example, analytic stability and whole-state norm preservation are returned alongside the scalar conclusions. Their inclusion does not, by itself, make them constrain the boundary absorber.
5. **Several objects still need an explicit mathematical identification.** In particular, the actual admitted state variations, the kernel transport, the boundary response, and the designated absorber are not yet constructed as one object with all the required links.
6. **The downstream C7/Euler dimension implication is now connected.** The September 23 `C7Euler` module uses the established return to construct complex scalars on the generated response; C7 gives complex rank one and the geometric n−1 count gives n=2. Its containment route shares the existing C7 proof, including through actual recursion. The count concerns that same induced complex structure. Existence of a full surviving realization and classification coverage remain separate. See [the downstream proof](../papers/no-free-parameters/c7-euler-selection.md).

## What we have

| Part | Checked result | Scope that matters |
| --- | --- | --- |
| Structural closure | Exact pair-valued output, proper carriage of both states, predecessors, and future reproductive histories. | Consequences of a supplied proposal and reproductive branch. Intrinsic generation is not encoded by the structural interface alone. |
| Actual recursion | The produced state is the next input. Derivatives compose at the updated states. Admitted variations remain admitted at later returns. | This is actual state recursion, not an independently chosen operator power. |
| Produced response | Every actual pair response is `(0,w)`, where `w` is the complete actual Σ′ response. | Extra state content is retained. No requirement that all of Σ′ fit in a line. |
| Stationarity and balance | Exact return gives zero kernel variation. Differentiating a verified joint horizontal/phase formula gives cancellation. A nonzero phase contribution forces a nonzero horizontal contribution. | Nonzero contribution to the return must be distinguished from a nonzero phase tangent before applying the joint derivative. |
| Kernel metric | Exact Gram-kernel return gives `T* T = I`, inner-product preservation and norm preservation. | No separate isometry assumption is needed for this same transport on its RKHS. |
| Mixed return invariant | For skew `Q` and `T=aI+bQ`, exact return is equivalent to `a²I−b²Q²=I`. With `b≠0`, quadratic closure follows. Nonzero response gives `Q²=−ω²I` and `a²+ω²b²=1`. | The two-term family and its identification with the actual return are supplied construction formulas. |
| Scalar algebra and Euler | The generated real algebra has dimension two; its complex representation, Euler half-return and a positive full return are constructed. | Dimension two and positive period are outputs on this route. This result concerns the generated algebra acting on the response. |
| C7 contradiction | Non-C7 gives a nonzero kernel-pair defect; exact reproduction gives zero defect; contradiction yields response exhaustion. | The available versions and their exact inputs are distinguished below. |
| Dimension consequence | Response exhaustion plus a complex absorber line and the response count `n−1` give `n=2`. A cyclic-module route also derives the complex line. | The line/count and geometric identifications must concern the same actual boundary response. |
| Measure and normalization | With the same measure, a nonzero `cK` cannot also reproduce unless `c=1`. This is propagated along actual returns. | The measure and its reproducing property are supplied; this result is separate from the main scalar/C7 conjunction. |
| Kernel-generated representation | Positive complex K generates an RKHS, a nonzero section-phase tangent and a basis-independent counting-integral representation. | The integral is on basis indices. It is not yet identified with the maintained geometric/whole-state measure. |

Sources: [structural and recursive modules](../Drk/Papers/DistinguishedReproducingKernel.lean), [return invariant](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean), [combined development](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean).

## C7: what exactly is established

In [Exhaustion.lean](../Drk/Papers/NoFreeParameters/Exhaustion.lean), `ResponseData` contains two complex subspaces, `admitted` and `absorber`, with `absorber ≤ admitted`. Its `C7` means:

> `admitted = absorber`.

The older generic recursive proof has this dependency chain at the same state Σₙ:

```text
actual reproductive output + its verified Gram representation
                         ↓
                  kernel defect = 0
                         ↑ contradiction
non-C7 + same returned-response containment + finite absorber
                         ↓
            some kernel-pair defect is nonzero
                         ↓
                        C7
```

This is a valid checked contradiction. The finite absorber and containment are used inside `JointResponse.kernel_defect_of_not_c7`; they are not unused declarations in that version.

There is now a second proved version, added immediately before the pause: `kernel_defect_of_not_c7_twoTerm`. It requires the established skew two-term transport and the same containment, **but no finite-dimensional absorber**. Its companion exhaustion lemma uses

\[
T^*=2aI-T,\qquad T^*T=I,\qquad
v=2a\,Tv-T(Tv).
\]

If `Tv` lies in the absorber, it is also admitted; containment puts `T(Tv)` in the absorber too. The displayed identity then puts `v` there. No dimension counting is used. These two lemmas compile and their axiom dependencies have been checked.

**That connection is now implemented:** `recursive_scalar_conclusions_with_c7` uses the skewness already in `ScalarConclusions`, calls the new defect lemma and no longer has an `hfinite` argument. The general wrapper for an arbitrary transport retains its own finite-dimensional argument. The specialized result does not silently generalize beyond two-term skew transport.

The follow-up also constructs the absorber as the actual evaluated image T(A). Generator preservation Q(A)⊆A supplies forward preservation, while image membership supplies containment. The same contradiction then proves A=T(A), recursively with the full produced response. The later identification proof assumes that T(A) has no independent pair. The September 23 audit proves that, for a nonzero primitive line L, this assumption is equivalent to C7 under the established return. Its conditional theorem remains valid, but it is withdrawn as an independent C6 bridge. See the [corrected identification report](../papers/no-free-parameters/c7-evaluation-connection.md).

A complete theorem constructing the canonical nonzero absorber line and proving exhaustion could subsume C5 and C6 as consequences. They need not be separate selection assumptions. The present equality-only `ResponseData.C7` does not establish those construction properties. The subsequent `C7Euler` route now calculates the return-generated absorber and proves its orbit characterization, then uses C7 on that response to obtain the complex line and n=2. The older arbitrary evaluated-image statement is not silently changed into cyclic exhaustion.

The paper's real boundary line, the complex subspaces in `ResponseData`, the generated real operator algebra, and the complete state response are different definitions in the code. The review did not find a theorem identifying all of them. Recording that mapping is necessary to state precisely which version of the paper's C7 the established exhaustion proof supplies. It does not invalidate the contradiction.

## What the full conjunction actually uses

The main theorem is `ConjunctiveReturn.joint_recursive_consequences`. Its proof is connected as follows:

| Input group | Actual use |
| --- | --- |
| Reproductive branch and admitted variation | Produce the actual orbit, exact K output, transported variation and next-input admission. |
| Joint return formula and derivatives | Derive horizontal/phase cancellation along the transported variation. |
| Nonzero phase contribution and horizontal-generator identification | Derive nonzero `Q u`. |
| Kernel-preserving local flow and its derivative | Derive skewness of `Q`. |
| Same-return Gram formula and `b≠0` | Derive quadratic closure, the invariant, scalar-algebra dimension and Euler return. |
| Analytic presentation realization | Return the same stable analytic pair as an additional conclusion. It is not used to derive the scalar invariant. |
| Whole-state local metric preservation | Return preservation of the transported state norm. It is not used in the scalar-invariant proof, which gets its Hilbert metric information from Gram return. |
| Maintained measure | Not an input to this theorem. Its normalization theorem is proved separately. |

The subsequent C7 wrapper consumes the scalar result plus independently supplied `ResponseData` and containment. It does not recover those response data from the earlier horizontal derivative.

Within that wrapper, the zero-defect calculation uses skewness, the quadratic relation and the coefficient invariant. The scalar-algebra dimension and Euler identities are retained in the output, but are not used to obtain the contradiction. The new no-finiteness lemma needs even less: skewness and the two-term form suffice for its inverse identity. This is useful redundancy to record, not another missing requirement.

Likewise, recursion is proved, but the wrappers assume the Gram/containment hypotheses at every admitted state, or every orbit point. They establish C7 at successive actual states under those hypotheses. They do not currently prove the next state's containment hypothesis from the preceding state's C7. My earlier wording that C7 itself “feeds into” the next proof was too strong; the code proves C7 at both events and carries the actual state variation between them.

## What we need, and what can already be reused

| Item | Assessment |
| --- | --- |
| Replace the finite-dimensional C7 dependency on the two-term route | Ready to connect using the new defect lemma and the existing skewness result. |
| Replace separately supplied zero-defect, skewness, quadratic, dimension-two and positive-period assumptions | Existing proofs already supply these in the relevant route. Do not repeatedly reintroduce them as independent obligations. |
| Identify the boundary response and generated absorber | Still needs a concrete definition/identification from the same construction. `ResponseData` is currently supplied, not calculated from the actual admitted-curve response. |
| Establish returned-boundary containment, if this route is retained | Existing local-increment and scalar-correction lemmas offer conditional ways to prove it. Their own hypotheses still need verification for the intended boundary construction. Substituting an arbitrary projection would not provide that verification. |
| Connect nonzero phase tangent to the nonzero phase contribution used in balance | The tangent theorem exists. The needed nonzero image under the joint derivative is not supplied by that theorem alone. This is a candidate bridge to inspect, not a reason to add another datum clause. |
| Connect maintained metric and measure | Exact Gram return already supplies the kernel-space metric result. An actual Gram-action formula supplies a state-response metric result. The generic whole-state chart and the geometric measure still require their prescribed identifications. |
| Identify the two-term return and local flow intrinsically | Their consequences are proved; their status as the actual K-generated boundary action remains an explicit realization input. |
| Apply the dimension conclusion | Reuse the proved C7 and scalar/cyclic results, while supplying the same-response complex-line/CR-count identifications. No further contradiction argument is needed merely to repeat C7. |
| Complete CH² selection | Provide a full surviving realization and the coverage/uniqueness statement. A checked `n=2` implication alone does not construct that realization. |

These are not all necessarily new theorems. Some are connections between existing results; others require interpreting the paper's construction precisely enough to know what mathematical proposition must be proved. The [assumption ledger](lean-state-review-assumptions-2026-09-22.md) separates the two.

## What we do not need to impose

- C7 as an additional premise in the contradiction proof.
- Finite-dimensional absorption on the skew two-term route.
- A separately postulated scalar-algebra dimension or positive return period on the newer invariant route.
- Ambient openness merely to follow admitted variations and obtain recursive balance; the admitted-curve proofs already avoid it.
- A claim that every extra state direction produces a defect, or that all state content lies in the boundary absorber.
- A failed operator on every direction. One genuine kernel-pair defect excludes exact return.
- A scalar/projective form for every possible defect. Any nonzero defect violates exact K return; the quadratic family additionally has an explicit scalar defect formula.
- Separate vanishing of the angular response. The complete evaluated return must reproduce K; individual response components may remain nonzero and balance.
- An invented nonzero scalar defect to manufacture a line. The Riesz-defect route is optional.
- Eigenvector decompositions, Selberg trace, or counting repeated response copies as prerequisites for the existing invariant/defect proof. The active build has no Selberg-trace argument.
- Renormalizing the measure or pairing after a candidate fails reproduction.

The optional lemmas can remain useful without becoming mandatory DRK requirements.

## Status by paper and source consistency

The active build has **25 implementation modules plus three aggregate entry files**, totaling 4,232 lines. DRK and FPL are active. Logicality and thermodynamics have intake/plan files but no theorem modules in this build.

The imported algebraic archive contains 12 Lean files, totaling 57,979 lines, outside the active build. This review inventoried their roles and checked the application dependency boundary; it did not reverify every archived proof. Independent Hermitian, projective and CH² geometry could be ported. The selected-branch bridge files depend on legacy DRK modules and supplied selection/source packages, so they cannot be counted as an upstream v2 selection proof without another dependency review. Some later “target” modules prove membership in a catalogue of named laws, rather than the geometric laws themselves.

Two source/status issues should stay visible during discussion:

- The current DRK source requires K to be properly carried by input and output separately. The imported FPL companion and Logicality use a strict input-to-output growth chain. The active structural interface follows the current DRK formulation. Strict growth has not been derived by the present results.
- Older README/status passages say C7 is an active selection assumption or that scalar periodicity remains an input. Those descriptions apply to older routes and are misleading if read as the status of the latest contradiction/invariant route. This review records the distinction; it does not rewrite the source papers.

## Verification and review boundary

The review-time `PYTHONUNBUFFERED=1 make check` run passed: 2,919 build jobs, 16 check files and 262 theorem dependency reports. All 72 imported-file hashes, three publication checksums and the existing exact integral/matrix checks passed. At that point the two additional no-finiteness lemmas were separately audited. They and the later evaluation connectors are now listed in the standard check files; see the [verification log](verification.md) for the follow-up run.

An additional sweep of the compiled active environment checked all 564 project declarations, including 405 theorem constants (some generated/private). Their combined axiom dependencies are only `propext`, `Classical.choice` and `Quot.sound`, with no custom axiom or `sorryAx`. All 37 local links in the review and ledger resolve. These checks do not cover the frozen historical algebraic archive as a new build.

“No custom axioms” is a statement about proof dependencies. It does not mean that theorem hypotheses, typeclass assumptions, or proposition-valued structure fields have been derived from DRK. The review distinguishes proof validity, hypothesis discharge and intended-object identification.

## Suggested discussion order

1. Agree on the exact boundary-response objects to which the established C7 theorem applies, preserving the distinction from Σ′.
2. Review containment and the joint phase/transport identifications against the source construction and existing proofs. Decide which are already justified and which need an explicit bridge.
3. Then simplify the active proof chain: remove obsolete inputs, connect the maintained measure, and feed the established C7 result into the geometric selection theorem.

The review itself did not change Lean. The implementation follow-up described above was subsequently requested by the author; it does not add new datum requirements.

## Discussion follow-up: tracing evaluation into the absorber

The author's clarification locates the absorber within the evaluation of the same admitted Σ: compatibility with K and its symmetries constrains the evaluated residual, the generated response balances, the total kernel multiplier becomes unity, and Σ′ supports the next cycle. This directs the audit toward the actual residual calculation rather than toward imposing a separately chosen finite response channel.

**Correction to the initial trace:** the assistant inserted angular vanishing by following an older formalization. The author rejected that step. It is not required by the stated explanation, nor is it a premise of the active mixed-return invariant or C7 contradiction connectors. The condition to trace is balance of the complete evaluated return. This does not assert that all angular components vanish separately.

The following corrected trace was checked without changing Lean source:

| Step in that argument | Existing code | Finding |
| --- | --- | --- |
| Evaluate the same admitted state and retain the same K | `Closure`, `Analytic`, `RecursiveResponse` in v2 | Structural exact output and actual recursion are proved from the branch. A supplied analytic realization connects the action with presentation limits. |
| Equivalent presentations give the same evaluated value | `Analytic.Presentations.stable_unique` and the same-action realization results | Available for verified equivalent presentations and common limits. A residue extracted from those values must use the construction's prescribed extraction/transport; this extraction is not yet defined in v2. |
| Obtain residue naturality under the datum's symmetries | Legacy `closure_forces_residue_naturality` | Proves the commuting equality from supplied “evaluate after transport” and “transport after evaluation” identities. Those identities are not calculated by the generic theorem. |
| Balance the actual joint response | `recursive_balance`, `balanced_contributions_nonzero_iff`, `scalar_consequences_of_joint_return` | The differentiated horizontal and phase contributions sum to zero; either can be nonzero, and a nonzero phase contribution forces a nonzero horizontal one. This is first-order balance, not by itself the full finite-return identity. |
| Compute the combined evaluated return | `gram_identity`, `kernelDefect_of_quadratic` | For the established skew/quadratic two-term transport, the full Gram return has multiplier `a²+ω²b²`. The operator's nonzero response components need not be deleted to obtain this scalar factor. Identifying this calculation with the actual evaluation of Σ remains the relevant connection. |
| Force unity and zero kernel defect | `ellipse_iff_return`, `kernelDefect_of_quadratic`, the actual recursive zero-defect theorem | Available once the same evaluation is identified. With K nonzero, exact return forces the displayed multiplier to be one. The fixed-measure theorem separately excludes repairing reproduction by a new scalar representative under the same measure. |
| Use the generated absorber in C7 and retain the cycle | Existing C7 contradiction and produced-response recursion | These results remain proved. Identifying their boundary-response/absorber data with the actual evaluated residual is the connection to supply. |

For comparison, [NoFreeParameters/Basic.lean](../../Drk/Papers/NoFreeParameters/Basic.lean) and [the older DRK residue arguments](../../Drk/Papers/DistinguishedReproducingKernel.lean) contain a different route, with supplied angular-elimination/scalarity fields. The legacy [definition of scalar boundary residue](../../Drk/Papers/BoundaryScalarObstruction/Basic.lean) means radiality of an angular factor. A search found no concrete constructor discharging the named frame-independence-to-scalarity fields, but **discharging them is not a required step of the corrected route**. Those predicates must not be substituted for balance of the full evaluated return.

This yields a precise review target: identify the **residual actually computed by evaluating Σ**, its transformation law under the actual K-preserving symmetries, and how its combined contributions enter the returned kernel. Determine whether this evaluation realizes the established balance and full return invariant, and generates the same first-order absorber used by C7. These are properties to calculate from that construction, not new datum axioms. Neither an angular-zero input nor a field simply asserting the desired evaluated result would establish that connection.

Scalar-valued evaluation, scalarity of an aggregate residue, a first-order absorber line and the entire state response remain distinct objects. The trace must explain their intended relationship while retaining the full produced content in Σ′. No requirement that all of Σ′ lie in one line has been introduced.
