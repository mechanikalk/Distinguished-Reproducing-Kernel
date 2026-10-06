# FPL Lean map

October 5, two successive evaluations: **the actual shared successor has now
been calculated twice, carrying its produced kernel and content into the next
evaluation. The result retains the kernel and transports the direction and
content antipodally.**
The existing one-event construction and core datum are unchanged.

[SuccessiveReturnEvaluation](../../Drk/Papers/NoFreeParameters/SuccessiveReturnEvaluation.lean)
uses the existing `GlobalReturnSuccessor` action on either signed kernel
branch. Write an admitted state as
\(\Sigma=(K,\delta,\nu,\{f_i\})\), let
\(\eta=\operatorname{companion}(\delta,\nu)\), and let \(Q\) be its same
regenerated intrinsic commutator. The carried unit frame already gives
\(Q^\dagger=-Q\), \(Q\nu=-\eta\), and \(Q^2=-I\); these identities are
not added as return assumptions. Direct substitution in the actual successor
gives

\[
\begin{aligned}
\Sigma_1&=\bigl(K,\delta,-\eta,\{z\mapsto f_i(Q^\dagger z)\}\bigr),\\
\Sigma_2&=\bigl(K,\delta,-\nu,\{z\mapsto f_i(-z)\}\bigr).
\end{aligned}
\]

In English: the first evaluation turns the carried direction into its
negative companion. The second turns it into its negative original direction.
Each content component follows the same return. The internal kernel field is
the calculated first output, and the second evaluation reads that produced
field; it is not reset independently. Before invoking kernel invariance, the
second kernel calculation is \(K(Q^2z,Q^2w)=K(-z,-w)\). Canonical kernel
invariance makes this exactly \(K(z,w)\), with no scalar normalization.

The forward coordinate actions are \(Q,Q\). Section evaluation uses inverse
pullbacks \(Q^\dagger,Q^\dagger\). Since \(Q^\dagger=-Q\), these inverse
factors can also be written as the proposed pair \(-Q,Q^\dagger\), whose
composite is \(-I\). This is one action represented on coordinates and
sections, not two separately chosen returns. On the full homogeneous
\(\mathbb C^3\) carrier, the composite is
\(\operatorname{diag}(-I_2,1)\), not \(-I_3\); the distinguished line is
retained. Both compact and noncompact branches use this same calculation.

The section formula is \(f(-z)\), not generally \(-f(z)\). It negates first
jets, fixes constant sections, and takes a kernel section \(k_w\) to
\(k_{-w}\). The maintained two-argument kernel itself is unchanged. Because
the carried direction is nonzero, \(\Sigma_2\ne\Sigma\). Four evaluations
return the entire stored state: \(\Sigma_4=\Sigma\).

Scope: these are derived identities of the existing CH2 construction, whose
kernel already returns at every evaluation. They establish its whole-state
four-cycle; they do not impose that period on other DRK realizations or prove
that a general realization must use this finite commutator action. No
finite-cycle weakening of the core datum is made here.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed
with 3,134 build jobs, 72 check files and 875 dependency reports, including
seven new theorem reports. The regression proving
\(\operatorname{succ}^2(\Sigma)\ne\Sigma\) passed. Only the permitted standard
axioms occurred. All source-integrity and exact-arithmetic checks passed;
161 pre-existing source files remained unchanged. See the
[verification record](../../checks/successive-return-evaluation-verification.json)
and [full log](../../checks/successive-return-evaluation-make-check.log).

October 5, universal-selection attempt: **universal selection is not yet
established. The remaining scalar presentation condition is now audited in
both directions, rather than treated as an independent action identification.**
The existing constructor-specific selection proof remains intact, and its
quadratic remains a derived result.

Under the existing exact-branch and C4 hypotheses, carriage, and initial
canonical-kernel identification in `GeneratedPresentationSelection`, fix a
pair \(u,v\), its associated full commutator matrix \(Q\), an actual event
\(\Sigma_j\), and an allowed presentation
\(\alpha\). The new converse theorems prove

\[
 \begin{aligned}
 &\left[\forall z,w,\quad
   \lim_{\epsilon}[V^\alpha_{K,\epsilon}(\Sigma_j)]_1(z,w)
       =K_{\Sigma_j}(Qz,Qw)\right]\\
 &\qquad\Longleftrightarrow
    \left[\forall z,w,\quad K_n(Qz,Qw)=K_n(z,w)\right]\\
 &\qquad\Longleftrightarrow Q^2=-I.
 \end{aligned}
\]

In English: exact closure already fixes every allowed presentation's kernel
limit to \(K\). Specifying that same limit as \(K(Qz,Qw)\) therefore tests
whether the proposed \(Q\) preserves \(K\); it does not determine how the
actual successor transports its content. `presentation_limit_iff_kernel_return`
and `presentation_limit_iff_quadratic` prove this without assuming the
calculated limit or quadratic in either equivalence.

The existential version allows the event, presentation and pair to vary:

\[
 \begin{aligned}
 &\exists j,\alpha,u,v,\quad
   \forall z,w,\ \lim_{\epsilon}[V^\alpha_{K,\epsilon}(\Sigma_j)]_1(z,w)
           =K_{\Sigma_j}(Q(u,v)z,Q(u,v)w)\\
 &\qquad\Longleftrightarrow
   \exists u,v,\quad Q(u,v)^2=-I
   \quad\Longleftrightarrow\quad n=2\qquad(n=m+2).
 \end{aligned}
\]

`exists_future_presentation_iff_quadratic_pair` and
`exists_future_presentation_iff_dimension_two` establish these equivalences.
The converse uses the previously calculated CH2 companion pair. It identifies
no arbitrary successor with that pair's action. The existential pair is the
freely quantified pair of the existing scalar endpoint; it is not asserted
to be extracted from an arbitrary state's carried data. Allowing later events does
not strengthen this particular scalar criterion, even when the whole state
evolves. This does not rule out a proof using constraints on the actual
section action across several events.

The source and dependency audit located the same unresolved construction:
the full intrinsic-generation requirement must constrain the **actual
produced sections**, or force an actual future kernel defect. The generic
`JointResponse.Requirements.c3` is still an uninterpreted predicate; no
operational relation connects it to those section images. The frozen
[FPL intrinsic-generation statement](tex/no-free-parameters-hybrid.tex)
requires that connection but does not prescribe a finite update. The current
[section-commutator calculation](/Users/socrates/projects/physics/fpl/papers/no-free-parameters/tex/anchor-response-transport.tex:326)
derives the geometric generator and distinguishes its curvature response
from the section projection update. Neither result establishes that an
arbitrary reproductive event acts by the finite matrix \(Q\).

Consequently the scalar supplier has not been proved from C3 here, and its
existence cannot be inserted as C3's definition to claim universal selection.
This is a limitation of the current formal construction, not a counterexample
to the intended full datum. No extra requirement or axiom has been added.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed
with 3,133 build jobs, 71 check files and 868 dependency reports. The
presentation-selection suite now has eight reports, including all four new
converses. Compiled signature checks confirm that the equivalences have no
external calculated-limit premise; the existential statements also have no
externally supplied event, presentation or pair. Only the permitted standard
axioms occurred. Source integrity, all exact-arithmetic checks, and the
unchanged-source hash comparison passed. See the
[verification record](../../checks/universal-selection-supplier-verification.json)
and [full log](../../checks/universal-selection-supplier-make-check.log).

October 5, generated-action connections: **the existing content, carrier,
section-operator and presentation results are now connected without adding a
datum clause or changing C3.** The earlier routes remain intact.

[GeneratedContentConnections](../../Drk/Papers/NoFreeParameters/GeneratedContentConnections.lean)
uses admission in the existing analytic sector
to obtain the unique RKHS representative of each content component. It then
identifies the representative of the actual produced content with the same
generated section operator, through every recursive iterate. Writing
\(c_i(\Sigma)\) for that derived representative and \(U\) for the existing
section operator, the result is

\[
 c_i(\operatorname{succ}(\Sigma))=U c_i(\Sigma),\qquad
 c_i(\operatorname{succ}^{\,j}(\Sigma))=U^j c_i(\Sigma).
\]

In English: there is no separately chosen section attached to each cycle.
Its evaluations determine it uniquely from the actual state's content.
Testing another continuous section operator on admitted kernel-section states
likewise identifies it with this same \(U\). These statements use the existing
analytic realization; they do not construct a new RKHS or equate the whole
state with a section.

[GeneratedOperatorCoherence.operator_comp](../../Drk/Papers/NoFreeParameters/GeneratedOperatorCoherence.lean)
connects the calculated weighted
kernel-section images to composition on the complete section space:

\[
 U_{f,\mu}U_{g,\nu}=U_{f\circ g,\,\nu(\mu\circ g)},\qquad
 U_{f,\mu}k_x=\overline{\mu(x)}\,k_{f(x)}.
\]

In English: the same carrier composition determines the full operator
composition, including its line factors. `projective_operator_comp` derives
the composite labels and factors from the existing homogeneous matrix
multiplication formulas for both signed kernels. The represented domain and
nonvanishing chart denominators remain explicit. No independent composition
law or inverse label map is needed for this equality.

[GeneratedPresentationSelection](../../Drk/Papers/NoFreeParameters/GeneratedPresentationSelection.lean)
connects one calculated future presentation
directly to selection. Let \(\Sigma_j=\operatorname{succ}^{\,j}(\Sigma)\) and
\(Q=uv^\dagger-vu^\dagger+\operatorname{tr}(uv^\dagger-vu^\dagger)I\). For one
already allowed presentation \(\alpha\), the construction calculation is

\[
 \forall z,w,\quad
 \lim_{\epsilon}\bigl[V^\alpha_{K,\epsilon}(\Sigma_j)\bigr]_1(z,w)
       =K_{\Sigma_j}(Qz,Qw).
\]

Given the initial identification with the canonical \(K_n\), carriage and
recursive admission propagate it to the future event. C4 and exact
reproduction then give the proved chain

\[
 \forall z,w,\ K_n(Qz,Qw)=K_n(z,w)
 \quad\Longrightarrow\quad Q^\dagger Q=I
 \quad\Longrightarrow\quad Q^2=-I
 \quad\Longrightarrow\quad n=2\quad(n\ge2).
\]

In English: only the presentation's evaluated kernel component needs
calculating. Its produced whole state is unrestricted. Limit uniqueness is
used in \(\mathbb C\), so the new endpoint also removes the earlier
Hausdorff-state requirement. The quadratic, independent action equation,
repeated internal-kernel identifications, covariance, and determinant balance
are not supplied selection premises. The constructor specialization supplies
the calculation from the already defined shared action; it is a compatibility
check of that existing selection theorem.

**Remaining scope:** the presentation limit displayed above is still a
construction calculation for the same allowed event. These bridges do not
prove that every solution of the full intrinsic-generation requirement has
that return. C3 has not been redefined to assume it. Selection is proved for
the calculated shared-return construction; universal necessity of that
construction remains to be established.

Verification: the full `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check`
passed with 3,133 build jobs, 71 check files and 864 dependency reports,
including all thirteen new reports. Only the permitted standard Lean axioms
occurred. Imported-source integrity and all exact-arithmetic checks passed.
The verified Lean and check sources remained unchanged during the run. See
the [verification record](../../checks/generated-action-connections-verification.json)
and [full log](../../checks/generated-action-connections-make-check.log).

October 5, C1–C4 connection audit: **C4 supplies the identification with the
actual action once ONE already allowed presentation has been calculated.**
It is unnecessary to supply a separate action equality or to calculate every
equivalent presentation again. This is a consequence of the existing
requirements, not a new datum condition.

On an admitted input, well-definedness and the existing analytic realization
give a common output \(y\). Every allowed presentation converges to \(y\).
If the calculation of one such presentation gives \(y_{\mathrm{calc}}\),
uniqueness of the limit in the same Hausdorff output space gives
\(y=y_{\mathrm{calc}}\). `ClosureConnections.action_of_presentation_limit`
formalizes this using only well-definedness, the existing C4 realization,
and the calculated limit. The limiting filter is nontrivial, as in the
existing uniqueness theorem.

`future_action_of_presentation_limit` obtains well-definedness at any
actual future event from recursive admission. In particular, the following
contradiction is now connected directly to the existing defect theorem:

\[
 \begin{gathered}
  \Sigma_j=\operatorname{succ}^{\,j}(\Sigma),\qquad
  \lim_{\epsilon}V^\alpha_{K,\epsilon}(\Sigma_j)=(k,\Sigma'),\\
  \alpha\text{ is an allowed presentation},\qquad
  \operatorname{readout}(k)\ne\operatorname{readout}(K)\\
  \Longrightarrow\quad \Sigma\text{ is not admitted on that reproductive branch}.
 \end{gathered}
\]

`future_presentation_defect_excludes_admission` proves this without taking
the actual-output equation as a hypothesis. C4 supplies that equation;
C1/C2 and recursion supply its contradiction. The successor state is
unrestricted, and the test can occur at any finite iterate. The companion
`admitted_orbit_curve_of_presentation_limits` likewise derives the action
identity used in the existing recursive response calculation from one
calculated presentation per admitted input.

**C3 remains a requirement of the same datum throughout.** The general
`JointResponse.Requirements` currently stores `c3` as an uninterpreted
predicate. Its C1–C4 conjunction does not contain an operational equation
linking that predicate to the actual section images. This interface's
incompleteness is not a proof that the intended C3 is insufficient.
The concrete constructors and their proved returns remain available.

The source audit found no additional existing calculation making their
nontrivial common return an allowed presentation in every realization.
The next construction calculation is therefore narrower than independently
identifying an entire operator: establish one such presentation from C3
and compute it. C4 then identifies its output, and one calculated defect
in that presentation suffices for the recursive contradiction. An arbitrary
expression involving K cannot simply be added to the allowed presentations
to obtain the desired result. No new presentation, C3 axiom, or return-form
condition has been inserted by these bridges.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed
with 3,130 build jobs, 68 check files and 851 dependency reports. The
closure-connections suite now has fourteen reports, including all four new
bridges. Its regression checks use two presentations with different finite
prefixes, an evolving whole state, and a single future defect with arbitrary
produced state. Source integrity and exact numerical checks passed. See
`checks/c4-presentation-connection-verification.json` and
`checks/c4-presentation-connection-make-check.log`.

October 5, actual first-response calculation and necessity audit:
**the constructed successor now supplies its first-response identity directly
from actual admitted whole-state variations. Universal necessity of that
successor's finite-return formula remains open.** No datum field, admission
condition, or successor definition was changed in this step.

`FPL.ActualSuccessorJets.kernelSectionState` puts the actual section
\(k_{tv}\) into the existing whole state, retaining its carried kernel and
frame. For either signed kernel, the theorem
`successor_kernelSection_derivative` proves

\[
 \left.\frac{d}{dt}\right|_{t=0}
  \operatorname{content}\bigl(\operatorname{succ}(\Sigma_{tv})\bigr)(z)
   =J(Qv)(z).
\]

Here \(J(v)(z)=3\sum_i z_i\overline{v_i}\), and \(Q\) is exactly the shared intrinsic
return already computed from the carried frame. The parameter \(t\) varies
the section label in the input state; it is not flow time or an iteration
number. The derivative is pointwise in \(z\). No separate response identity
is assumed. `successor_derivative_matrix_unique` then proves the FOL statement

\[
 \forall R,\quad
 \left[\forall v,z,\quad
  \left.\frac{d}{dt}\right|_{0}
   \operatorname{content}\bigl(\operatorname{succ}(\Sigma_{tv})\bigr)(z)
      =J(Rv)(z)\right]
       \Longrightarrow R=Q.
\]

In English: any matrix describing all these actual first responses is the
same calculated carrier matrix. Derivative uniqueness and the injectivity
of the kernel's first-jet map supply this identification.

The admission and analytic scope are checked explicitly. On the noncompact
ball, each in-ball kernel section is represented by the existing RKHS's
`kerFun`; every tangent-label family is analytically admitted near zero.
This uses the existing realization equality between its RKHS kernel and
the signed kernel, not a newly supplied section representative. It asserts
neither RKHS-norm differentiability nor membership of a noncompact jet in
the finite algebraic section span. On the compact branch, the explicit
cubic calculation gives

\[
 J(v)=\tfrac14\bigl(k_v+i k_{iv}-k_{-v}-i k_{-iv}\bigr).
\]

Consequently a literal compact jet is admissible content, and the existing
finite successor sends it to \(J(Qv)\). This realizes the requested common
formula with \(a=0,b=1\); `sharedReturn_nonzero` proves \(bQ\ne0\).
The checks include actual changing compact content and the combined local
analytic-admission/derivative statement for the noncompact ball.

**What the universal audit found.** These theorems calculate and identify
the existing CH2 successor, whose definition already uses the shared return.
They do not quantify over every jointly generated solution in arbitrary
dimension. For such solutions, the remaining calculation is the actually
produced section image \(k_z\mapsto\psi_z(\Sigma)\) under their reproductive
event. The existing section-extension theorem determines the entire
continuous operator once those images are calculated. The existing
recursive-defect endpoint needs only one unavoidable actual event on a
branch, possibly at a future iterate; it does not require every possible
operator or state to fail.

The explicit source prescriptions were checked for this missing supplier:

- [generated-operators.tex:14](/Users/socrates/projects/physics/fpl/papers/no-free-parameters/tex/generated-operators.tex:14)
  calculates the kernel projection, and
  [section-state-candidate.tex:327](/Users/socrates/projects/physics/fpl/papers/no-free-parameters/tex/section-state-candidate.tex:327)
  proposes applying it to both carried
  sections. On their admitted RKHS sections that update is identity; the
  reconstructed packet is fixed (`anchor-response-transport.tex:119–152`).
  This is a calculation of that candidate, not a full-DRK counterexample.
- [anchor-response-transport.tex:178](/Users/socrates/projects/physics/fpl/papers/no-free-parameters/tex/anchor-response-transport.tex:178)
  and lines 225–244 calculate the weighted
  section lift once a carrier motion is specified. Lines 326–348 explicitly
  distinguish its curvature commutator from the projection's update.
- The [DRK source:314](/Users/socrates/projects/physics/fpl/papers/distinguished-reproducing-kernel/tex/main.tex:314)
  defines evaluation through a realization's
  stable family. It does not give an additional formula for that family's
  produced section images. Its co-generation requirement remains part of
  the target; `ClosureProposal` is not substituted for that full requirement.

The mixed-response quadratic is also retained with its exact operator.
For \(M=a_KI+b_Kzw^\dagger\), \(q=w^\dagger z\),
`KernelMixedResponse.scalarDyad_quadratic` implies

\[
 \bigl[M-(a_K+b_Kq/2)I\bigr]^2=(b_Kq/2)^2I.
\]

This centered operator has not been identified with the intrinsic skew
commutator. The already proved skew-part formula is instead

\[
 S(M)=Q((b_K/2)z,w)+i\operatorname{Im}(a_K-b_Kq)I.
\]

Exact kernel transport preserves this overlap-dependent scalar remainder
and conjugates the mixed response. Recursion alone therefore does not
eliminate it. A phase remainder must be connected to an actual output
defect before the existing future-defect exclusion theorem applies.
Neither this remainder nor an independently supplied finite-response
identity has been inserted into the datum.

Verification of this addition: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check`
passed with 3,130 build jobs, 68 check files and 847 dependency reports.
The ten new reports use only the permitted standard Lean axioms. Imported
source checks and all exact numerical checks also passed. The full log is
`checks/actual-successor-jets-make-check.log`; the scope and file hashes are
recorded in `checks/actual-successor-jets-verification.json`.

Current status, dimension-variable shared-return connection:
**the generalized higher-dimensional obstruction is now applied to the actual
computed action. Every nonempty reproductive branch of this shared-return
construction has complex dimension two, among candidates of dimension at
least two. The existing CH2 branch is the surviving instance of the SAME
constructor.**

The new `FPL.GlobalReturnSelection` keeps the whole-state type, the internal
kernel projection, the additional carriage condition, and the whole-state
successor content arbitrary. For the full intrinsic generator

\[
 Q=A+\operatorname{tr}(A)I,\qquad A=uv^\dagger-vu^\dagger,
\]

its action calculates the returned kernel by evaluating the kernel INSIDE
the input state at \(Qz,Qw\). On an admitted state, carriage supplies
\(K_\Sigma=K_n\). Exact return therefore gives

\[
 K_n(Qz,Qw)=K_n(z,w).
\]

The existing generalized obstruction contradicts this in every \(n>2\).
Only one admitted event is needed; no statement that every conceivable
operator fails is used. The higher-dimensional proof does not require
constructing the special two-dimensional companion vector.

**Quadratic dependency correction.** The quadratic is already a consequence
of this actual return, not an additional selection input. On the same
dimension-variable carrier, the calculation is

\[
 \begin{aligned}
  &\forall z,w,\ K_n(Qz,Qw)=K_n(z,w)\\
  &\quad\Longrightarrow Q^\dagger Q=I,\\
  &Q^\dagger=-Q\quad\Longrightarrow\quad Q^2=-I.
 \end{aligned}
\]

The first implication is the existing canonical-kernel rigidity theorem.
Skew-Hermitian symmetry is calculated for the full intrinsic commutator
\(Q=A+\operatorname{tr}(A)I\). Neither step assumes \(n=2\), uses the
two-dimensional companion construction, or supplies a quadratic separately.
The nonzero scalar quadratic then feeds the existing dimension theorem.
The same proved identity supplies the Euler exponential formula; it is not
requested again as an independent property of another operator.

`canonical_kernel_return_of_reproductive_branch`,
`unitary_of_reproductive_branch`, and `quadratic_of_reproductive_branch`
expose these steps in `GlobalReturnSelection`.
`dimension_two_of_reproductive_branch` consumes the last result directly.
`exponential_formula_of_reproductive_branch`,
`quarter_return_of_reproductive_branch`, and
`euler_half_return_of_reproductive_branch` supply, for that same generator,

\[
 e^{tQ}=\cos(t)I+\sin(t)Q,\qquad
 e^{(\pi/2)Q}=Q,\qquad e^{\pi Q}+I=0.
\]

All six new endpoints take the concrete construction, its admitted domain,
and its nonempty reproductive branch. None takes `hquad`, a separate
frequency, a represented second generator, or a dimension-two proof.
This exposes and connects a consequence already used inside the earlier
selection proof; it does not change the definition of the successor.

The older general `hquad` arguments in algebra and transport lemmas describe
what those reusable lemmas consume. They must not be counted as additional
DRK assumptions when their caller supplies this derived proof. In particular,
`ReturnInvariant.quadratic_of_return` and
`BackwardReturnSelection.quadratic_of_local_kernel_return` already derive
the corresponding quadratic for a specified nontrivial two-term return.
`CarriedAnchorFrame.tangentGenerator_square` separately calculates it for
the concrete CH2 existence construction. These are proved suppliers with
different scopes, not outstanding requests to assume the quadratic.

The FOL statement, for every intrinsic pair and every additional whole-state
update in this construction, is

\[
 \bigl[n\ge2\ \land\ \exists D\,
       \operatorname{ReproductiveBranch}(P_n,D)\bigr]
       \Longrightarrow n=2.
\]

`dimension_two_of_reproductive_branch` proves this directly. Its only
proof inputs beyond the concrete constructor are the admitted domain and
its nonempty reproductive branch. It has NO `hact`, `houtput`, nonzero-Q,
quadratic, determinant, trace-balance, covariance, or response-exhaustion
premise. Carriage and the action definition discharge the old local-output
condition. `higher_dimension_no_branch` states the exclusion explicitly.

`ch2_proposal` identifies the ENTIRE dimension-two proposal with the existing
`GlobalReturnSuccessor.proposal` by `rfl`: kernel, carriage, action, and whole
successor all coincide. `ch2_branch` then reuses its already constructed
nonempty recursive branch. The arbitrary successor parameter strengthens
the exclusion: additional evolving content cannot repair a defective first
component. It does not introduce a second return for that content.

This closes the dimension-selection connection for the implemented
shared intrinsic return. The scope remains explicit: its defining action
uses \(R=Q\). No theorem here says that every unspecified abstract
`ClosureProposal`, or every flow with generator Q, uses that action.
Complete DRK co-generation must not be silently replaced by that partial
interface. No further higher-dimensional counterexamples are needed for
this construction.

Verification: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed:
3,129 build jobs, 67 check files, and 837 dependency reports. This module's
thirteen reports use only the permitted standard Lean axioms. Checks include
the concrete nonempty CH2 branch, exclusion in every higher dimension,
evolving whole-state content, a computed zero output from a zero internal
kernel, retention of the full trace correction, and consumption of the derived
quadratic by Euler return, first jets, and the existing trace-balance results.
Imported-source and exact numerical checks also passed. The complete updated
record is `checks/global-return-quadratic-wiring-verification.json`, with the
full log in `checks/global-return-quadratic-wiring-make-check.log`. The earlier
`checks/global-return-selection-verification.json` records the pre-refactor
baseline with 831 reports.

October 4, constructive identification of the global successor:
**the shared action is now the actual successor of an explicitly constructed
closure proposal, with kernel exactness and recursive admission proved**.
This construction needs no supplied `hact` equality. It does not identify
an arbitrary pre-existing `P.action` with the global action by assumption,
and it does not assert that the complete DRK datum uniquely forces this
realization. Dimension selection within its dimension-variable constructor
is now supplied by `GlobalReturnSelection` above.

There are three connected parts to the calculation.

**One operator on the entire generated section space.** Starting with the
computed section images \(\psi_z\), the new
`DRK.KernelSectionExtension` constructs the operator on the existing RKHS.
Exact Gram return makes all finite linear relations between kernel sections
hold between their images; the dense kernel span gives a unique continuous
linear extension. No Hilbert operator or isometry is supplied as an input.
For the geometric action, the images are

\[
 \psi_z=\overline{\mu_G(z)}\,k_{\phi_G z}.
\]

The already calculated weighted kernel covariance gives their Gram identity.
The inverse label action and nonzero line factors make the extension onto.
The evaluation theorem derives, for EVERY section \(a\),

\[
 \mu_G(z)(U_Ga)(\phi_Gz)=a(z),\qquad
 (U_Ga)(x)=\mu_G(\phi_G^{-1}x)^{-1}a(\phi_G^{-1}x).
\]

The cocycle identifies the factor with \(\mu_{G^{-1}}(x)\).
This connects the completed Hilbert operator to the same explicit weighted
pullback used in the carrier calculations; it is not a second operator
chosen to agree only on test sections. The extension's covariance hypothesis
is a construction identity supplied by the geometric kernel calculation,
not an added DRK postulate. The theorem works in an existing realized RKHS;
it does not separately formalize the analytic Bergman-space construction.

**An explicit whole-state action with a computed first component.**
`FPL.GlobalReturnSuccessor` implements the anchor-centered quarter event of
the shared action. The state contains the internal kernel, its carried
unit determinant phase and unit direction, and arbitrarily indexed content
in the algebraic span of the SAME signed kernel sections. The companion is
derived rather than stored as another independent variable. The stored
phase is the tangent determinant datum \(\delta=\beta^\varepsilon\).

From the distinguished unit frame, calculate ONCE

\[
 Q=\operatorname{tangentGenerator}(\nu_0,m_0),\qquad
 Q^2=-I_2,\quad Q^\dagger Q=I_2.
\]

The concrete quarter event uses the full homogeneous carrier
\(\operatorname{diag}(Q,1)\). Its line denominator is one in this common
reference chart, so its section action is the previously derived
\(U_Qa(z)=a(Q^\dagger z)\). The full carrier's determinant one, inverse,
signed-form preservation, projective action, and section action are proved
and connected to that same successor. This orientation is a kernel-compatible
stabilizer on both signed branches; it is not silently equated to the
compact transvection bracket, whose source sign is reversed.

For a whole state \(\Sigma=(\kappa,\delta,\nu,(a_i)_i)\), compute

\[
 \kappa'(z,w)=\kappa(Qz,Qw),\qquad
 \Sigma'=(\kappa',\delta,Q\nu,(U_Qa_i)_i),\qquad
 \mathcal T(\Sigma)=(\kappa',\Sigma').
\]

Every content component uses the same \(Q\). The kernel really occurs
inside both states. The additional unit direction is proved nonzero, so
proper carriage is not represented by the proposition `True` or by the
kernel alone. The algebraic section span is preserved by the actual
pullback, rather than assuming arbitrary scalar functions are RKHS sections.

The maintained kernel is the explicit signed degree-three kernel. On the
constructed admitted sector, \(\kappa=K\), the frame is unit, and its
regenerated generator equals the ONE shared \(Q\). Kernel covariance now
proves \(\kappa'=K\); the action definition did not assign that answer
in advance. `actual_successor` identifies this computed update with
`proposal.successor` directly. The other core theorems prove exact kernel
return, frame/generator regeneration, and admission of the produced state.

The predecessor is explicit: retain the internal kernel and determinant
phase, use the companion as the prior direction, and apply the inverse
section transport to every content component. The forward action returns
exactly the given state. Together with the seed state this constructs the
nonempty reproductive branch. `KernelCarriage` is connected to the actual
internal-kernel field, enabling the existing history, symmetry, and fixed
kernel-readout theorems to use this branch without fresh admission or renewal
assumptions.

**The finite update and completed section operator are explicitly connected.**
`FPL.GlobalReturnRealization` restricts the chart formulas to the actual
evaluation domain \(X\), through its coordinate map \(c:X\to\mathbb C^2\).
The analytic realization identifies the maintained signed kernel there with
the existing RKHS kernel. The label action represents the SAME \(Q\).
On the noncompact unit ball, that label bijection and its inverse are
constructed from \(Q\) and \(Q^\dagger\); preservation of the ball is proved.
No separate ball-action or covariance hypothesis is needed there.
Kernel covariance is then derived from the already proved unitarity;
it is not another supplied return condition. The module constructs the
section operator above and proves both connections:

\[
 K_{\mathrm{out}}(c(z),c(w))
   =\langle U_Q k_z,U_Q k_w\rangle,
 \qquad
 [\forall x,\ a(x)=a_i(c(x))]\ \Longrightarrow
 [\forall x,\ (U_Qa)(x)=a_i'(c(x))].
\]

Here \(a_i'\) is read from the ACTUAL `proposal.successor`, not a separately
supplied update. The existing `KernelRealization` packages the same kernel
evaluator. For the noncompact branch this restriction matters: totalized
chart formulas on all of \(\mathbb C^2\) are not being called the Bergman
space. Construction of the analytic RKHS is still outside this adapter's
scope; its kernel realization is explicit. Likewise, the displayed content
identity applies when the restricted content has an RKHS representative.
It does not assert that every totalized algebraic section is such a section:
in the noncompact case a kernel label outside the ball can fail that condition.

The adapter therefore also constructs an analytic admitted sector for the
SAME proposal and action: every indexed content component must have an RKHS
representative. This property is proved equivalent before and after the
successor, using \(U_Q\) forward and \(U_Q^{-1}\) backward. It supplies a
nonempty reproductive branch with predecessors. On that branch, section
representatives come from admission, and their continued representation is
proved rather than assumed anew on each cycle. This is a restriction to
actual section content in the constructed realization, not another return
or a new necessity claim about every abstract DRK realization.

**What was constructed, and what was not equated.** The existing manuscript's
section-projection candidate applies \(P_K\), which is identity on admitted
RKHS coefficients. The source separately derives \(U_G\) and says it
commutes with that candidate; it does not claim these two actions coincide.
The transported candidate has content formula

\[
 (U_GP_Ka)(z)=\int
 \mu_{G^{-1}}(z)K(\phi_{G^{-1}}z,w)a(w)\,d\mu_K(w),
\]

which equals \(U_Ga\) for admitted RKHS content. The new construction is
therefore an explicit transported candidate, not a proof that the old
identity projection was secretly this nonidentity return. Source locators:
`generated-operators.tex`, `eq:section-operator` and `prop:section-projection`;
`section-state-candidate.tex`, `eq:sec-candidate` and `thm:sec-admission`;
`anchor-response-transport.tex`, `eq:anchor-exact-section-lift`.

The existence construction uses complex dimension two, the quarter event,
and the compatible-frame admitted sector. `GlobalReturnSelection` now
generalizes its computed action and proves that a nonempty reproductive
branch of that constructor forces dimension two. The finite existence module
proves chart and algebraic-section identities;
the RKHS-extension module proves the completion step once the analytic RKHS
and the same kernel covariance are realized. Neither silently substitutes
the partial `ClosureProposal` interface for complete kernel/state/operator
co-generation. Both the concrete successor and its dimension-variable
selection theorem avoid an `hact` premise. Necessity of this defining action
for every unspecified full-datum realization is outside these construction
theorems.

Verification: the final `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check`
passed: 3,128 build jobs, 66 check files, and 824 dependency reports.
The three new modules account for 47 reports; all dependencies are within
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
The checks include changing whole states and nonzero section content,
arbitrary-cycle transport by the SAME completed operator, and analytic
admission supplying representatives throughout the recursive history.
The imported-source verification and all exact ball, matrix, and
carried-anchor transport checks also passed. See
`checks/global-return-successor-verification.json` and
`checks/global-return-successor-make-check.log` for the complete record.

October 4, correction to the return's scope: **one return must act on the
whole admitted configuration**. The author explicitly rejects separate
returns reconstructed independently for different pieces of its content.
The carried frames, tangent action, homogeneous action, and section lift
must represent that same return. The previous independently reseeded
quarter-turn example is retained only as a diagnostic of the rejected
recipe; its discrepancy is not an obstruction to a shared CH2 return.

**Generate once, act everywhere.** In the carried reference frame, form the
single generator from the determinant companion as below, and retain its
full homogeneous return \(G_t\). Every section and every anchor is then
transported by that same \(G_t\). Other carried frames are data to transport,
not new occasions to choose a physical generator. The required scope is

\[
 \exists G\;\forall z,w:\quad
 \mu_G(z)\overline{\mu_G(w)}
 K(\phi_Gz,\phi_Gw)=K(z,w),
 \qquad \mu_G(z)=d_G(z)^{\varepsilon p}.
\]

Here the realization fixes the signed kernel, exponent, pairing, and line
factor. For the present CH2/CP2 section calculation \(p=3\).
This is a single action with exact comparisons across all its inputs.
Checking each input against an independently changed \(G_z\) does not
establish it. The displayed condition concerns the section realization;
it is not a new assertion that the entire abstract whole-state map must
be complex-linear.

The source's single section action is

\[
 (U_Gf)(z)=\mu_{G^{-1}}(z)f(\phi_{G^{-1}}z),\qquad
 U_G k_w=\overline{\mu_G(w)}k_{\phi_Gw}.
\]

The first formula acts on every section, not just the one used to identify
the carried frame. It determines the produced section content of the whole
configuration at once. The inverse and cocycle give
\(U_GU_H=U_{GH}\); for the fixed generated flow,
\(U_{G_t}^{\,j}=U_{G_{jt}}\). The generating frame travels with the
whole configuration and regenerates its generator along this orbit.
The construction does not reset that generator from each other content item.

**Different frame matrices can describe the same return.** If \(C_w\)
centers an input anchor and \(w'=\phi_Gw\), the representation between
centered input and output frames is

\[
 L_w(G)=C_{w'}G C_w^{-1},\qquad
 C_{w'}^{-1}L_w(G)C_w=G.
\]

Every such matrix reassembles to the identical \(G\). In particular, a
moving anchor requires its produced frame \(C_{w'}\); using \(C_w\)
on both ends would instead describe a fixed chart, not a recentered output.
For successive returns,

\[
 L_w(GH)=L_{\phi_Hw}(G)L_w(H),\qquad
 U_{C_{w'}}U_G=U_{L_w(G)}U_{C_w}.
\]

The section factors travel with these equations. If
\(y=\phi_{C_w}x\), then

\[
 \mu_{L_w(G)}(y)=
 \mu_{C_w^{-1}}(y)\mu_G(x)\mu_{C_{w'}}(\phi_Gx).
\]

Thus local frame changes do not introduce separate returns or adjustable
kernel multipliers. In a common tangent carrier, a passive unitary frame
\(F_i\) represents the fixed generator by \(F_i^\dagger QF_i\).
Replacing that matrix by the same numerical quarter-turn \(J\) in every
frame would produce different physical operators \(F_iJF_i^\dagger\).
Those agree only when the frame transitions commute with \(J\); this is a
test of that attempted reseeding prescription, not a restriction on
legitimate coordinate changes.

**The earlier phase test passes with the one shared return.** Let
\(Q=J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\)
be generated once. Its quarter return sends

\[
 e_1\longmapsto-e_2,\qquad
 ie_1\longmapsto-ie_2.
\]

Consequently the nonreal comparison
\(\left(16/(25-9i)\right)^3\) is returned unchanged. The earlier
independent construction instead used \(Q_{ie_1}=-J\) for the second
input, sending it to \(+ie_2\) and conjugating the comparison. That
was a change of physical return between inputs. The shared return also
passes arbitrary probe-pair comparisons and repeated-cycle tests.

**The associated compact dual can use the same action.** If that associated
geometry is retained, the one base return induces

\[
 (w,[s:v])\longmapsto
 \bigl(\phi_G(w),[s:D\phi_G|_w\,v]\bigr)
 \quad\text{on}\quad
 \mathbb P(\underline{\mathbb C}\oplus T^{1,0}\mathrm{CH}^2).
\]

The derivative preserves the tangent Hermitian metrics at source and
successor, hence the compact metric in each fiber. Composition is the
chain rule. This supplies no independent compact-fiber return and does
not declare the bundle to be the required whole-state format. It also does
not assert that a general SU(2,1) matrix preserves the fixed Fubini--Study
kernel on the underlying global projective CP2.

**Existing Lean already has the shared-action quantifiers.**
`KernelSectionTransport.kernel_unitary_invariant` uses one matrix for all
point pairs, and its `pullback`/`weightedAction` is one linear map on
functions. `ProjectiveKernelTransport.kernel_covariance` and
`chartPullback_section` use one full carrier for all sections; its
composition theorems retain all line factors.
`KernelTransport.adjoint_comp_eq_id` and `inner_preserved` extend exact
kernel-section comparisons to the entire generated Hilbert space through
the density of kernel sections. They assume one continuous linear section
operator; they do not already construct the explicit canonical-RKHS lift.
The manuscript supplies that lift analytically. No new conditional Lean
wrapper was added for this correction.

The remaining identification is between this one represented action and
the complete reproductive successor. The carried-frame construction alone
does not prove uniqueness of the global action or dimension selection.
The numerical regression now includes eight shared-return checks, sixteen
shared kernel-pair checks, and four passive-frame compatibility checks.
All pass. See `checks/single-return-transport-verification.json`.

October 4, carried-anchor reconstruction: **the anchor already supplies the
missing second tangent input in the CH2 coherent-pair realization**. The
following construction uses the determinant phase retained in the actual
anchor section. It corrects the earlier statement that a coherent pair
necessarily needs an independently supplied second tangent. That statement
missed the determinant datum in complex rank two. This is a construction
on CH2, with its compact counterpart retained; it is not a derivation of
rank two from the full datum.

**Extract the inputs from the same state.** On the regular coherent-pair
locus write the carried content as

\[
 a=e^{i\theta}e_z,\quad b=e^{i\phi}e_w,\quad
 c=\langle a,b\rangle_K,\quad 0<|c|<1,
 \qquad n=\frac{\operatorname{Log}_wz}{d_g(w,z)}.
\]

The paper identifies this pair with \((b,c,n)\); these are coordinates of
its existing content, not three new state objects. Its metric convention
is \(g=4\operatorname{Re}h\), so \(\nu=2n\) is an \(h\)-unit tangent
vector. The coherent anchor gives a unit element of
\((\det T^{1,0}X)^\varepsilon\), with \(\varepsilon=-1\) for CH2 and
\(+1\) for CP2. In an orthonormal anchor-centered frame, let its actual
phase be \(\beta\). The tangent determinant datum is
\(\delta=\beta^\varepsilon\), and its companion is forced:

\[
 m=\delta(-\overline\nu_2,\overline\nu_1),\qquad
 \nu^\dagger m=0,\quad m^\dagger m=\nu^\dagger\nu=1,
 \quad\det[\nu,m]=\delta.
\]

This retains the anchor phase that the raw affine point-pair trial lost.
For a unitary tangent chart change \(V\), the anchor transforms by
\(\beta'=(\det V)^\varepsilon\beta\); consequently
\(\delta'=(\det V)\delta\) and \(m'=Vm\). The second input is
therefore intrinsic, including when \(\det V\ne1\).
The source calculation is
`../papers/no-free-parameters/tex/dual-and-restricted-realizations.tex`,
Proposition `dual-frame-bundle`, especially `dual-frame-reconstruction`.
The extraction and reconstruction of \((b,c,n)\) are in
`anchor-response-transport.tex`, Proposition `anchor-coordinates`.

**Transport the whole homogeneous carrier.** In line-last order \((z,1)\),
put

\[
 X_\eta=\begin{pmatrix}0&\eta\\-\varepsilon\eta^\dagger&0\end{pmatrix},
 \quad A=\nu m^\dagger-m\nu^\dagger,\qquad
 [X_\nu,X_m]=\begin{pmatrix}-\varepsilon A&0\\0&0\end{pmatrix}.
\]

The zero bottom-right entry is calculated from orthogonality, rather than
imposed by dropping a line term. Likewise,

\[
 \operatorname{tr}A=0,\quad A^2=-I_2,\qquad
 Q=-\varepsilon A,\quad Q^2=-I_2,\qquad
 R_t=\cos t\,I_2+\sin t\,Q.
\]

Thus on the noncompact branch this is exactly the existing intrinsic
formula \(Q=A+\operatorname{tr}(A)I=A\). The compact branch has the
source bracket's opposite sign. No independent scalar-quadratic or
trace-balance premise was used in this CH2 frame calculation.

For an arbitrary anchor \(w\) in the affine chart, set

\[
 s=\sqrt{1+\varepsilon\|w\|^2},\quad
 M=I_2-\frac{\varepsilon ww^\dagger}{s(1+s)},\quad
 H_w=\begin{pmatrix}M&w/s\\-\varepsilon w^\dagger/s&1/s\end{pmatrix},
 \quad C_w=H_w^{-1}.
\]

These preserve \(\operatorname{diag}(\varepsilon I_2,1)\), have determinant
one, and send \(0\) to \(w\) and \(w\) to \(0\), respectively.
Transport the actual sections by \(U_{C_w}\), read the resulting anchor
phase \(\beta\), and set
\(q=\phi_{C_w}(z)\), \(\nu=q/\|q\|\). These supply exactly the
centered frame above. The complete carrier return in the original chart is

\[
 G_t=H_w\begin{pmatrix}R_t&0\\0&1\end{pmatrix}C_w.
\]

It generally has nonzero entries coupling the distinguished line to the
tangent coordinates. These entries must travel with the state. A further
carrier chart change \(B\) replaces \(G_t\) by \(BG_tB^{-1}\), not by
recomputing a tangent generator from two transformed point labels.

**Reconstruct the produced sections, including their phases.** Write
\(d_G(x)=(G(x,1))_{\rm last}\),
\(\phi_G(x)=(G(x,1))_{\rm tangent}/d_G(x)\), and
\(\mu_G(x)=d_G(x)^{3\varepsilon}\). Then

\[
 (U_Gf)(x)=\mu_{G^{-1}}(x)f(\phi_{G^{-1}}x),\qquad
 U_Ge_x=\frac{\overline{\mu_G(x)}}{|\mu_G(x)|}e_{\phi_Gx}.
\]

Accordingly the produced carried sections for this family are
\(a_t=U_{G_t}a\), \(b_t=U_{G_t}b\). In this particular anchor-fixing
flow \(b_t=b\) and \(\langle a_t,b_t\rangle_K=c\). Equivalently, with
\(r=d_g(w,z)\), reconstruct

\[
 \nu_t=R_t\nu,\quad n_t=\nu_t/2,\quad
 z_t=\operatorname{Exp}_w(rn_t),\qquad
 a_t=\frac{c}{\langle\widetilde a_t,b\rangle_K}\widetilde a_t,
\]

where \(\widetilde a_t\) is any unit coherent section above \(z_t\).
Here tangent vectors in the centered chart are transported back to \(w\)
before applying \(\operatorname{Exp}_w\). The coefficient has modulus one
and removes only the arbitrary choice of section representative. It is
not an adjustment of the maintained kernel or measure. The source section
lift and its pairing preservation are in `anchor-response-transport.tex`,
`eq:anchor-section-generator` and `eq:anchor-exact-section-lift`.

The generating-frame reconstruction is recursive: \(m_t=R_tm\), the carried
determinant is unchanged, and \(A_t=R_tAR_t^\dagger=A\). Hence
reconstructing this generating frame in the produced whole state recovers
the same generator, and another step gives \(G_sG_t=G_{s+t}\).
The family still has a parameter \(t\); this calculation does not assert
that a particular event in it has already been identified with the full
DRK successor. Independently repeating the generator construction for
each other content item does not establish the required common action.
The shared-return calculation above instead keeps one physical return
and proves exact kernel comparisons across its inputs.

A concrete comparison diagnoses the discarded independent construction.
On the noncompact branch,
take the same anchor \(b=e_0\), determinant phase one, and radius
\(\rho=3/5\). The two state directions \(e_1\) and \(ie_1\) produce
quarter-turn endpoints \(-e_2\) and \(ie_2\), respectively. Their normalized
section comparison changes from

\[
 \left(\frac{16}{25-9i}\right)^3
 \quad\hbox{to}\quad
 \left(\frac{16}{25+9i}\right)^3.
\]

These are distinct complex conjugates. All carrier denominators in this
centered test are one, so no section factor was omitted. This rules out
identifying the separately generated returns with one common linear RKHS
unitary. Under the author's clarification, this independently reseeded
recipe is not a construction of the required single return. The shared
return above preserves the same comparison exactly. The diagnostic does
not impose complex linearity on the abstract whole-state map or claim
that all nonlinear state dynamics fail.

**What the compact dual contributes.** In the present construction,
\(\mathbb C^2\) is the tangent space
\(T_L^{1,0}X\simeq\operatorname{Hom}(L,\mathbb C^3/L)\);
\(\mathbb C^3\) retains both the homogeneous line and its quotient.
The negative lines form CH2 inside the underlying projective space
\(\mathbb P(\mathbb C^3)=\mathrm{CP}^2\). The inclusion preserves complex
and projective structure, but it does not replace the hyperbolic metric
and kernel with their compact counterparts:

\[
 K_-(z,w)=(1-z\cdot\bar w)^{-3},\qquad
 K_+(z,w)=(1+z\cdot\bar w)^3.
\]

There is also an intrinsic associated compact-dual bundle
\(\mathbb P(\underline{\mathbb C}\oplus T^{1,0}\mathrm{CH}^2)\).
The source constructs these CP2 fibers; it does not identify them with
the entire state or with the U(2) frame fiber. Using a CH2-by-CP2 product
would instead give the separately proposed kernel \(K_-K_+\).
For this reconstruction, retain \(K_-\) as the maintained candidate and
retain the compact dual as associated geometry. Treating CP2 as a
projection of the whole state would lose at least the coherent section
phase unless that data is separately retained.

**Verification scope.** The source supplies the coherent-state/determinant
identification. `CarriedAnchorFrame.lean` proves nine statements, including
companion uniqueness and the existing intrinsic generator's quadratic.
`ProjectiveKernelTransport.lean` now also proves full-carrier composition,
the denominator and section-factor cocycles, and composed section
reconstruction. The analytic state-to-frame map, full successor
identification, and dimension selection are not thereby formalized.

The full `make check` passed: 3,125 build jobs, 63 check files, and 777
theorem dependency reports, using only the existing foundational axioms.
The new exact Gaussian-rational probes check 216 weighted kernel pairs,
216 reconstructed section values, 36 fixed-anchor values, determinant-phase
covariance, centering independence, and generator regeneration. They also
verify the expected cross-state mismatch above. Both signed branches are
retained. The verification record is
`checks/carried-anchor-transport-verification.json`.

October 4, origin of the CH2 phase defect: **the tested point-pair
interpretation has a presentation obstruction before dimension selection**.
The intrinsic commutator takes tangent vectors at a carried basepoint.
The failing trial instead inserted two affine point coordinates into that
formula and interpreted its exponential as their whole-state successor.
The resulting rule depends on the coordinate origin. This diagnosis does
not change the correct tangent-vector theorems in Lean or assert a defect
of CH2. The following is a written exact calculation, not a new Lean theorem.

**First trace the phase signal without changing the kernel.** For an
orthogonal pair with squared radii alpha,beta in (0,1), compare (u,v)
with (-u,v). At t=pi/(2 sqrt(alpha beta)), the prescribed coherent-section
comparison before and after the raw pair update is, on BOTH signed branches,

\[
1+\left(\frac{1-\alpha}{1+\alpha}\right)^p,
\qquad
1+\left(\frac{1-\beta}{1+\beta}\right)^p,
\qquad p=n+1>0.
\]

Exactness of this particular comparison forces alpha=beta. This is a
necessary balance for that prescription and slice, not a new universal
datum clause. No determinant character was dropped: tr(A)=0 for the
entire phase family, hence the output character is identically one.
Including the input rotation's prescribed common character multiplies
both comparisons by the same phase and leaves their difference nonzero.

Equal radii still do not repair the full coherent-circle prescription.
For u perpendicular to v, both with squared radius r in (0,1), put
kappa=((1-r)/(1+r))^p. Compare the actual section pairs
S=(e_u,e_v) and S'=(-e_(-u),e_v). The same quarter-turn, with the
generator recomputed and the extra section phase retained, gives

\[
\begin{aligned}
S&\longmapsto(e_{-v},e_u),&
S'&\longmapsto(-e_{-v},e_{-u}),\\
\langle S,S'\rangle&=1-\kappa,&
\langle F(S),F(S')\rangle&=-1+\kappa.
\end{aligned}
\]

The defect is -2(1-kappa), nonzero in both branches. The base endpoint
motion changes components while the linear section lift retains the
independent phase on its original component. This is an active-content
test; it must not be relabeled as two passive presentations of one state.

**An earlier, genuinely passive presentation test isolates the origin.**
Work in complex dimension two, with epsilon=-1 for the ball and +1
for the compact chart. Let u=a e_1, v=b e_2, 0<a,b<1, D=1+epsilon b^2.
The SAME canonical geometry has a determinant-one form-preserving carrier
change

\[
g=\begin{pmatrix}
1&0&0\\
0&D^{-1/2}&-bD^{-1/2}\\
0&\varepsilon bD^{-1/2}&D^{-1/2}
\end{pmatrix},\qquad
g^\dagger\operatorname{diag}(\varepsilon,\varepsilon,1)g
=\operatorname{diag}(\varepsilon,\varepsilon,1).
\]

Its projective coordinate change is

\[
\phi(z_1,z_2)=\left(
\frac{\sqrt D\,z_1}{1+\varepsilon b z_2},
\frac{z_2-b}{1+\varepsilon b z_2}\right).
\]

It centers the chart at the second point: phi(v)=0 and
phi(u)=(a sqrt(D),-b). In the original chart Q=ab J_2, so at
t=pi/(2ab) the raw point prescription gives F_t(u,v)=(-a e_2,b e_1).
But recomputing the same raw formula in the recentered coordinates gives
Q(phi(u),0)=0, hence

\[
F_t(\phi(u),\phi(v))=(\phi(u),0),\qquad
(\phi\times\phi)F_t(u,v)
=\left(\left(0,-\frac{a+b}{1-\varepsilon ab}\right),
        (b\sqrt D,-b)\right).
\]

Their second endpoints differ. This also holds for a=b; imposing equal
radii cannot remove the chart dependence. All relevant denominators are
positive. Thus the prescribed coherent-section frame phases are one on
this test, and retaining the raw nonzero bundle factors cannot identify
the different endpoints. The recentered anchor is still the nonzero
section e_0: a zero point coordinate is not zero carried content.

This is a direct instance of the DRK presentation obstruction when both
charts describe the same intrinsic candidate event. The source explicitly
specifies transporting chart outputs to a common space
(`distinguished-reproducing-kernel/tex/main.tex`, lines 314–338), and rejects
unequal outputs there (lines 362–371). Lean already has
`Analytic.unequal_limits_exclude_stability` and
`Analytic.unstable_excludes_admission`. Inequality in the produced-state
component suffices; this route does not require promoting the optional
pair metric to a datum assumption. If a reference point is itself carried,
it must be transformed too; it cannot silently reset to the new chart origin.

**The missing terms are computable carrier transport.** Put k=ab and
H=diag(Q,0) for this trace-zero example. The correct transformed generator
is

\[
\widetilde H=gHg^{-1}
=\begin{pmatrix}
0&k/\sqrt D&kb/\sqrt D\\
-k/\sqrt D&0&0\\
-\varepsilon kb/\sqrt D&0&0
\end{pmatrix}.
\]

It has a nonzero projective velocity (kb/sqrt(D),0) at the new origin.
The raw recomputation Q(phi(u),0)=0 loses precisely these terms involving
the carried line. The exponential identity
exp(t gHg^(-1))=g exp(tH)g^(-1) restores consistency between charts for
this same flow. Correct tangent transport uses the derivative of phi
and the moved basepoint; in particular Dphi_0(v)=bD e_2, not phi(v)=0.

This identifies the next construction calculation without adding a new
selection hypothesis: derive the tangent inputs and base line from the
same whole state, transport the full homogeneous generator, and reconstruct
the produced sections with their prescribed connection. The source's
whole coherent pair is represented by the carried anchor, overlap and
unit tangent direction (`anchor-response-transport.tex`, lines 13–57);
its commutator inputs are tangent directions (lines 326–339).
The compact-dual construction explicitly uses the moving tangent
Hom(L,V/L), including its source line. The raw replacement of these data
by two endpoint coordinates was not proved by `IntrinsicGeneratorRecursion`.

Exact rational checks of the carrier form, inverse, conjugated generator
and differing output anchors passed on both signs (compact b=3/4,
sqrt(D)=5/4; noncompact b=3/5, sqrt(D)=4/5). This diagnoses the failed
successor interpretation. It does not yet identify the corrected intrinsic
construction as the full DRK action or close dimension selection.

October 4, exclusion clarification and a new failing family: **one actual
required kernel defect suffices to exclude a realization; a successful
orbit does not rescue it**. To exclude a dimension, derive such a failure
for every purported DRK realization in that dimension. No proof that every
extra direction fails is needed. The successful component cycles recorded
below are not evidence that a higher dimension satisfies the full datum.

There is now an exact defect for the state-dependent pair update, with Q
recomputed from each pair. It uses the source's kernel-derived coherent
comparison, rather than an independently chosen Euclidean norm. For every
n>2, take three mutually orthogonal carrier vectors u,u',v with

\[
\|u\|^2=\|u'\|^2=\alpha,\qquad \|v\|^2=\beta,\qquad
0<\alpha,\beta<1,\quad\alpha\ne\beta.
\]

The pairs W=(u,v) and W'=(u',v) have the same Gram matrix
diag(alpha,beta). They are related by a unitary fixing v. Their full
computed generators Q=A+tr(A)I both have tr(A)=0. At the same time
t=pi/(2 sqrt(alpha beta)), their actual pair updates are

\[
F_t(W)=\left(-\sqrt{\alpha/\beta}\,v,
                  \sqrt{\beta/\alpha}\,u\right),\qquad
F_t(W')=\left(-\sqrt{\alpha/\beta}\,v,
                  \sqrt{\beta/\alpha}\,u'\right).
\]

Use the source's prescribed coherent sections
e_z=K(.,z)/sqrt(K(z,z)), with p=n+1, and its direct-sum comparison

\[
C((z,w),(z',w'))=\langle e_z,e_{z'}\rangle+
                           \langle e_w,e_{w'}\rangle.
\]

No factor of the returned kernel is adjusted. For the noncompact kernel,
the two evaluated comparisons are exactly

\[
\boxed{C(W,W')=1+(1-\alpha)^p,\qquad
       C(F_tW,F_tW')=1+(1-\beta)^p.}
\]

For the compact kernel they are 1+(1+alpha)^(-p) and
1+(1+beta)^(-p). Hence both branches have a nonzero comparison defect.
The choice u=e_1/2, u'=e_3/2, v=e_2/3 gives t=3pi and the respective
noncompact values 1+(3/4)^p and 1+(8/9)^p; compactly they are
1+(4/5)^p and 1+(9/10)^p. All unused coordinates can be zero, so this
is one symbolic family in every n>2. Both input pairs have the same
internal coherent overlap and contrast.

This is a failure of the recomputed pair map in an actual comparison
derived from K. If the first component of an actual DRK event evaluates
as C_F(x,y)=C(Fx,Fy), this mismatch immediately excludes that event by
`RecursiveDefectSelection`. The two pairs would then be evaluation
arguments, and need not separately be admitted states. What is not yet
supplied is that actual-output identification: the current intrinsic
pairStep acts on tangent-carrier vectors, while the source's coherent
pair is a proposed whole-state presentation. Its direct-sum comparison
and metric are computed in `paired-section-response.tex`, lines 13–36;
the source labels the embedding metric a diagnostic and does not identify
pairStep as its reproductive action.

A check of the intended surviving dimension prevents overstating this
result. The same unrestricted coherent-pair interpretation of pairStep
also fails in n=2. At an orthogonal unequal-radius pair, use the
fixed-Gram phase variation (iu,0). The same quarter-turn moves it to
(0,iv_out). With the prescribed coherent-section lift, including its
connection term, its squared norm changes from f(alpha) to f(beta), where

\[
f(r)=\frac{p r(1+p r)}{(1+\varepsilon r)^2},\qquad
f'(r)=\frac{p[1+(2p-\varepsilon)r]}{(1+\varepsilon r)^3}>0.
\]

Here epsilon=-1 or +1 is the signed branch. The connection and metric
are calculated in `section-state-candidate.tex`, lines 152–199. Thus
unequal radii produce a defect there as well. The result rejects the
unrestricted successor interpretation under this comparison; it does
not by itself prove the desired dimension selection. No new admission,
metric-preservation, exhaustion or scalar-return premise has been added
to the datum or to Lean. The first task remains identification of the
actual reproductive output, with this explicit failing family available
for the contradiction route once that identification is proved.

October 4, attempt to identify the computed return as the DRK successor and
force P=I: **neither conclusion has been established**. The attempted
connections below expose a distinction between the state derivative and
the fixed-generator carrier flow. These are new written calculations;
Lean and the datum's assumptions are unchanged.

**Identifying the successor by an actual presentation.** The existing C4
interface offers a direct uniqueness argument. On an admitted branch,
`Analytic.Realizes` makes every presentation of the actual output converge
to (K, successor(Sigma)). Therefore computing just one of those same
presentations as

\[
\lim_i A(\Sigma,\pi,i)=(K,F(\Sigma))
\]

would prove successor(Sigma)=F(Sigma), by uniqueness of limits in the
Hausdorff output space with a nontrivial limit filter. No separately
postulated action equality, ambient admitted neighborhood or differentiability
would be needed for that step. Both output components must be calculated.
The section convolution and the transported Gram integral calculate the
kernel component; neither calculates the full produced state as pairStep.

The source's explicit section-state construction instead calculates
Sigma_a -> Sigma_(P_K a): `section-state-candidate.tex`, equations
sec-candidate and sec-derivatives. Its anchor transport is shown to commute
with the identity action on admitted section content, rather than being
identified with that action (`anchor-response-transport.tex`, immediately
after Proposition anchor-return-transport). `KernelCarriage` identifies the
internal kernel; `KernelRealization` constructs its sections. Neither defines
a pair-valued readout of the whole successor or provides the missing content
presentation. Thus the unique-limit route has not yet identified pairStep
as the full DRK successor.

**Compute the pair successor before differentiating it.** In the specified
pair construction, let W=[u v] and use its actual Gram matrix G=W^dagger W.
Set

\[
J_2=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
A=WJ_2W^\dagger,\quad \tau=\operatorname{tr}(J_2G),\quad
Q=A+\tau I,\quad M=J_2G+\tau I_2.
\]

Then QW=WM, so induction on powers and the exponential series calculate
the successor on the same pair as

\[
\boxed{F_t(W)=e^{tQ(W)}W=W e^{tM(G(W))}.}
\]

This is the existing `IntrinsicGeneratorRecursion.pairStep`, expressed with
two columns. The same unitary step preserves G, so iteration gives
F_t^[k](W)=W exp(ktM) and recomputes the same Q. These are consequences
of the specified construction, without assuming the generator stays fixed
under a variation of the input state.

Indeed, write B=exp(tM). For an arbitrary real variation V of W,

\[
\begin{aligned}
\delta G&=V^\dagger W+W^\dagger V,\\
\delta M&=J_2\delta G+\operatorname{tr}(J_2\delta G)I_2,\\
DF_t(W)[V]
 &=VB+W\int_0^1e^{(1-r)tM}(t\,\delta M)e^{rtM}\,dr.
\end{aligned}
\]

This is the full derivative of this candidate pair update. It includes the
variation of its regenerated generator. For the projector P onto im(W),

\[
(I-P)DF_t(W)[V]=(I-P)V B.
\]

Since B is invertible, transverse variations are retained. Along a
fixed-Gram family, delta G=0, so the derivative simplifies to VB. In
particular, for an orthonormal pair and a unit w orthogonal to it, the
curve W(s)=[cos(s)u+sin(s)w, v] has fixed Gram I_2. Directly,

\[
F_t(u,v)=(\cos t\,u-\sin t\,v,\ \sin t\,u+\cos t\,v),\qquad
DF_t(W)[(w,0)]=(\cos t\,w,\sin t\,w).
\]

The frozen matrix exp(tQ(W)) would instead send (w,0) to (w,0).
These are different derivatives: `KernelJetGenerator.flow_derivative`
varies time with Q fixed, whereas `RecursiveResponse.hasFDerivAt_orbit`
varies the input to the actual whole-state successor. Their identification
cannot be made by renaming variables.

There is also a precise failure of the attempted channel-containment step.
The calculated displacement (R-I)x is pair-supported when tau=0.
`WholeStateResponse.exhaustion_of_actual_action` needs full successor
differences F(s+hv)-F(s) in that channel. The transverse calculation above
does not satisfy that containment. In particular, a half-turn on a fixed
balanced Gram leaf gives F(W)=-W and DF[V]=-V, while the ambient coordinate
return remains I-2P. A whole-state half-turn does not by itself establish
P=I on the ambient kernel carrier.

**Forward composition and several cycles.** Define star here as kernel
convolution with the same maintained measure, without an adjoint. The
explicit transported-section kernel in the calculation below satisfies

\[
G_s\star G_t=G_{s+t},\qquad K\star G_t=G_t\star K=G_t.
\]

This follows by inserting G_t(z,w)=chi(t)K(z,R(t)w), applying the same
kernel covariance and reproduction integral, and retaining
chi(s)chi(t)=chi(s+t). Under trace balance, at t=pi/omega,

\[
R(t)=I-2P,\qquad R(t)^2=I,\qquad G_t\star G_t=K,
\qquad (u,v)\longmapsto(-u,-v)\longmapsto(u,v).
\]

Therefore this explicit recursive two-cycle does not force P=I. The
calculation concerns the section/pair construction; it is not a claimed
realization or counterexample to the complete DRK datum.

**Symmetry route.** Transport of the same pair gives
P_(Uu,Uv)=U P_(u,v) U^dagger. Admitting all such pairs would make their
planes collectively span the carrier. It would not make one pair's plane
the whole carrier. A nonzero projector invariant under every unitary
isotropy symmetry would equal I: otherwise a unitary exchanging a vector
in its image with one in its orthogonal complement contradicts invariance.
Here the current projector moves with the pair. No existing supplier proves
that it depends only on the maintained K and basepoint. `KernelCarriage`'s
kernel-symmetry equality does not assert that evolving content or its
current pair plane is fixed by every symmetry.

The current result is thus an explicit candidate successor formula, its
full state derivative and its forward recursive composition. Identifying
it with the full DRK successor still requires calculating the produced-state
part of an actual reproductive presentation. Even that identification,
by itself, would not turn the displayed recursive identities into P=I.
A selection proof must derive a constraint from the joint construction
that excludes this surviving complement, or use a different obstruction.
No exhaustion, single-channel or scalar-quadratic premise has been added.

October 4, explicit finite-return calculation: the specified transported-section
construction and the existing intrinsic pair update can now be evaluated
without assuming a common Euler formula. The results below are written
calculations, checked against the cited Lean definitions and identities;
the new integral composition and closed exponential expression have not been
added as Lean theorems. They do not declare the section/pair construction to
be the complete co-generated DRK successor.

**The actual section integral.** Put p=n+1. In the noncompact ball model,

\[
K_-(z,w)=(1-z\cdot\bar w)^{-p},\qquad
d\mu_- = \frac{n!}{\pi^n}\,d\lambda_{2n}.
\]

For a multi-index alpha, the kernel coefficient and the fixed-measure moment
are reciprocal:

\[
C_\alpha=\frac{(n+|\alpha|)!}{n!\alpha!},\qquad
\int x^\beta\bar x^\alpha\,d\mu_-(x)
=\frac{\delta_{\alpha\beta}}{C_\alpha}.
\]

Consequently the calculated reproduction and its complete first-jet matrix
are

\[
\int K_-(z,x)K_-(x,w)\,d\mu_-(x)=K_-(z,w),\qquad
p\int\bar x_i x_j\,d\mu_-(x)=\delta_{ij}.
\]

These are the coefficients of the maintained pairing, not an adjustment
at evaluation. The compact calculation has the same reciprocal-moment
identity, with

\[
K_+(z,w)=(1+z\cdot\bar w)^p,\qquad
C^+_\alpha=\frac{p!}{\alpha!(p-|\alpha|)!},\quad |\alpha|\le p,
\qquad
d\mu_+=\frac{(2n+1)!}{\pi^n(n+1)!}
 (1+|x|^2)^{-2n-2}d\lambda_{2n}.
\]

Angular orthogonality and the radial beta integral give
integral x^beta conjugate(x^alpha) dmu_+ = delta_(alpha,beta)/C^+_alpha
on these polynomial degrees. Thus its convolution also returns K_+
exactly and its complete first-jet matrix is I_n.

On the section candidate Sigma_a -> Sigma_(P_K a), the
produced-state derivative is P_K and its first-jet restriction is I_n.
This is the linear section candidate described in `SectionRecursion`,
not the commutator flow and not a requirement that every DRK state be fixed.

**Transport followed by reproduction.** Keep both branches, with epsilon=-1
for the noncompact kernel and epsilon=+1 for the compact determinant-section
kernel. For a form-preserving homogeneous transformation g, let phi_g be its
affine action and d_g its affine denominator. Its prescribed section factor is
m_g(z)=d_g(z)^(epsilon p). On the common charts, the actual kernel of U_g P_K is

\[
\begin{aligned}
(U_gf)(z)&=m_{g^{-1}}(z)f(\phi_{g^{-1}}z),\\
G_g(z,w)&=m_{g^{-1}}(z)K(\phi_{g^{-1}}z,w)
          =\overline{m_g(w)}K(z,\phi_gw).
\end{aligned}
\]

Use the original reproducing measure on the same section space. At n=2,
these are dmu_- = 2/pi^2 dV and
dmu_+ = 20/pi^2 (1+|x|^2)^(-6) dV, as fixed in the source
`compact-dual-kernel.tex`. Hermitian symmetry, the reproduction integral and
`ProjectiveKernelTransport.kernel_covariance` give the first composition
directly:

\[
\begin{aligned}
\int G_g(x,w)\overline{G_g(x,z)}\,d\mu(x)
 &=m_g(z)\overline{m_g(w)}
   \int K(\phi_gz,x)K(x,\phi_gw)\,d\mu(x)\\
 &=m_g(z)\overline{m_g(w)}K(\phi_gz,\phi_gw)\\
 &=K(z,w).
\end{aligned}
\]

The inverse-pullback expression gives the other composition by the same
reproduction calculation:

\[
\int G_g(z,x)\overline{G_g(w,x)}\,d\mu(x)=K(z,w).
\]

Thus (U_g P_K)^* (U_g P_K) = (U_g P_K)(U_g P_K)^* = P_K.
These are equalities for the two composed kernels. The transported kernel
G_g itself need not equal K. In particular, this calculation supplies no
formula identifying the output of the full DRK action with det(R) times K.
All prescribed section factors remain in the calculation.

**The intrinsic finite return on first jets.** Now use the same single pair,
A=uv^dagger-vu^dagger and tau=tr(A). Its homogeneous stabilizer flow is

\[
g(t)=\operatorname{diag}(e^{tA},e^{-t\tau}),\qquad
\det g(t)=1.
\]

The affine return and the section character are therefore calculated as

\[
Q=A+\tau I,\qquad R(t)=e^{t\tau}e^{tA}=e^{tQ},\qquad
\chi_\varepsilon(t)=e^{\varepsilon pt\tau}
                     =(\det R(t))^\varepsilon.
\]

For j_v(z)=p z dot conjugate(v), the actual section and relative jet actions
are

\[
U_tj_v=\chi_\varepsilon(t)j_{R(t)v},\qquad
U_tk_0=\chi_\varepsilon(t)k_0,\qquad
\operatorname{Hom}(\mathbb Ck_0,\text{first jets}):
  j_v\longmapsto j_{R(t)v}.
\]

The character cancels in this induced Hom because its source and target
carry that same calculated character. This is
`KernelSectionTransport.relative_jet_transport`; no returned kernel is
rescaled. The first and second real-time derivatives at zero are j_(Qv)
and j_(Q^2 v), respectively. The remaining calculation is the complete
matrix exponential, not a postulated two-term return.

For an independent pair, set Delta=||u||^2 ||v||^2-|v^dagger u|^2>0 and
let P project orthogonally onto span_C{u,v}. P is calculated from this
pair's Gram matrix, as in the square calculation below. Since
A^2=tau A-Delta P, putting J=A-(tau/2)P gives

\[
J^2=-\omega^2P,\qquad
\omega^2=\Delta+\frac{(\operatorname{Im}\tau)^2}{4}.
\]

On the pair plane Q=(3 tau/2)I+J; on its orthogonal complement Q=tau I.
The resulting full return is

\[
\boxed{\displaystyle
R(t)=e^{t\tau}(I-P)+e^{3t\tau/2}
 \left(\cos(\omega t)P+\frac{\sin(\omega t)}{\omega}J\right).}
\]

This expression has R(0)=I and R'(t)=Q R(t), which also verifies it without
assuming the desired quadratic on the complete carrier. Trace balance is
not imposed in this formula. Under the specialization tau=0, it becomes

\[
\boxed{\displaystyle
R(t)=I+(\cos(\omega t)-1)P+\frac{\sin(\omega t)}{\omega}Q,
\qquad Q^2=-\Delta P,\quad\omega=\sqrt\Delta.}
\]

Its Hermitian and skew-Hermitian parts are H=I-P+cos(omega t)P and
S=sin(omega t)Q/omega. Direct multiplication gives

\[
[H,S]=0,\qquad H^2-S^2=I,\qquad R(t)^\dagger R(t)=I.
\]

The difference from the previously proposed common Euler return is exactly

\[
R(t)-\left(\cos(\omega t)I+
              \frac{\sin(\omega t)}{\omega}Q\right)
   =(1-\cos(\omega t))(I-P).
\]

Away from full-period times, that common formula holds precisely when P=I.
At the half-turn the calculated return is I-2P, becoming -I when P=I.
Dropping the complement term gives a Gram defect
-sin^2(omega t)(I-P); keeping the calculated term gives exact Gram return.
Thus that defect belongs to the truncated formula, and cannot be attributed
to this actual exponential. At half-period times the displayed Gram defect
is zero even if the two returns differ; a Gram identity alone does not
identify their finite action.

Finally, `IntrinsicGeneratorRecursion.pairStep_generator` and
`pairStep_iterate` recompute the same Q from the moved pair and give this
same return with t replaced by kt after k cycles. The pair plane, its
projector and its Gram invariants are preserved. This checks the recursive
loop of the specified pair update; iteration retains the complement term.
The new result is the explicit finite return and both section compositions.
Unconditional DRK selection still needs the full reproductive construction
to supply a further constraint that eliminates the complement, or a
different dimension obstruction derived from the full joint datum.

Independent numerical verification checked the closed expression against a
separately coded Taylor matrix exponential with scaling and squaring, using
standard-library complex arithmetic: six dense independent pairs in
dimensions 2, 3 and 4, including nonzero-trace and trace-balanced cases,
at 39 times. Maximum entrywise differences were 2.85e-15 for the full
exponential, below 8.2e-15 for the balanced residual identity and 4.20e-15 for
the half-turn. These are numerical checks of the written derivation,
not additional Lean verification or full DRK realization tests.

Earlier Lean verification, before the written calculation above: the integrated
`make check`, including the acceleration module, passed:
3124 build jobs, 62 check files and 763 theorem dependency reports, using only
Lean's standard `propext`, `Classical.choice` and `Quot.sound` axioms.
Imported-source, ball-family and matrix checks also passed. The actual run
and source hashes are recorded in
[the verification record](../../checks/actual-return-acceleration-verification.json).

October 4, audit of the revised determinant / central-remainder / evaluated-image
routes: the determinant cancellation route is valid with its calculated
actual-output formula, but the other two proposed shortcuts do not discharge
the remaining construction. This is a written audit; Lean is unchanged.

1. `DeterminantConnections.orbit_determinant_one` consumes the formula that
   the actual output is det(U(state)) times K. Exactness then fixes that
   determinant to one at each admitted event. `TraceReturn` additionally
   needs an admitted continuous variation and its computed derivative to
   identify the same Q. Differentiating the discrete orbit index does not
   supply that variation. `CommutatorSelection.dimension_two_of_actual_return`
   already packages this chain with a nonzero scalar quadratic. For n>=2,
   `QuadraticCommutatorSelection.dimension_two` does not need the trace
   step at all once that same full single-pair quadratic is proved.
2. `KernelMixedResponse.scalarDyad_skew_generator_iff` detects failure of
   identification with a specified tangent generator, not a Gram defect.
   `RecursiveDefectSelection.future_parts_failure_excludes_admission`
   requires an actual future output and an already proved parts failure;
   it does not produce either from a nonzero central remainder.
3. `ConjunctiveReturn.recursive_evaluated_response_with_c7` constructs
   the absorber as T(A), and proves T(A)=A. Its inputs already include
   `ScalarConclusions` (hence the quadratic) and invariance of the supplied
   A. Surjectivity on A does not prove dim_C A=1 or cyclicity from a seed.
   `JointResponse.higher_complex_dimension_kernel_defect` still needs the
   one-dimensional absorber and n-1-dimensional admitted response.

The central-remainder issue has a direct algebraic check. If S=Q+i rho I,
then [H,S]=[H,Q]. The remainder cannot create noncommutation. Its other
contributions also need not cause a balance failure:

\[
H^2-S^2=H^2-Q^2-2i\rho Q+\rho^2I.
\]

This is not merely an arbitrary choice of scalar-dyad coefficients. For the
actual noncompact degree-three mixed kernel derivative, take

\[
d=\frac{2+\sqrt3+i\sqrt{5\sqrt3-7}}3,\qquad q=1-d,
\qquad a=\frac3{d^4},\qquad b=\frac{12}{d^5}.
\]

These are `scalarCoefficient false 1` and `pairCoefficient false 1` at
overlap q. Let e=(1,1)/sqrt(2), w=sqrt(|q|) e and z=q/sqrt(|q|) e.
Both points lie inside the unit ball since |q|^2=(sqrt(3)-1)/3<1, and
their linear-first overlap is q. With P=e e^dagger, their calculated mixed
matrix is M=aI+bqP, with nonzero off-diagonal entries. The identities

\[
|d|^2=|4-3d|^2=\sqrt3,\qquad
|a|=|a+bq|=1
\]

give M^dagger M=I. Consequently both reconstructed-part equations hold,
while its calculated central remainder is nonzero:

\[
\operatorname{Im}(a-bq)
=-\frac{4(705+41\sqrt3)}{729}\operatorname{Im}d<0.
\]

These identities were independently checked in exact quadratic-field
arithmetic. They are written calculations, not newly added Lean theorems.
They refute the implication from nonzero central remainder to Gram failure
for the actual mixed-kernel coefficients. They do not identify M as the full
DRK successor or assert a full DRK realization. The existing mixed-operator
covariance preserves its Gram identity under exact unitary transport; it
does not supply an inevitable later defect. A future defect must still be
calculated from the actual successor's output law.

October 4, follow-up calculation of the reproductive action: **the requested
scalar acceleration and same-action commutator identification remain open**.
The following is a written calculation added after the recorded verification;
it does not change Lean or claim a new formal theorem.

The section reproducer is P_K f(z)=integral K(z,x)f(x) dmu(x), with
P_K restricted to H_K equal to the identity. For a calculated section symmetry
U(t) preserving H_K, reproduction on both sides therefore gives

\[
P_K U(t) P_K\big|_{H_K}=U(t).
\]

Thus inserting actual section reproduction preserves the differentiated
transport; it does not introduce a scalar acceleration. On the relative
first-jet carrier the already calculated intertwiner gives

\[
G_Q J_p(v)=J_p(Qv),\qquad G_Q^2J_p(v)=J_p(Q^2v).
\]

The raw section action also has its prescribed determinant character. Its
generator on these jets is G_Q+lambda I, so its square retains
G_Q^2+2 lambda G_Q+lambda^2 I. The intrinsic relative Hom action cancels that
character and leaves Q^2, rather than changing Q^2 to a scalar. See
`KernelJetGenerator.determinant_weighted_jet_derivative`,
`relative_determinant_jet_derivative` and `generator_intertwines_jet`.
The section candidate is not asserted to be the full co-generated DRK action.

Here is the full matrix calculation for that remaining square. Write

\[
\begin{gathered}
A=uv^\dagger-vu^\dagger,\quad Q=A+tI,\quad
\alpha=u^\dagger u,\quad\beta=v^\dagger v,\quad c=v^\dagger u,\quad
t=c-\bar c=\operatorname{tr}A,\\
\Delta=\alpha\beta-|c|^2,\qquad
D=\beta uu^\dagger+\alpha vv^\dagger-\bar c\,uv^\dagger-c\,vu^\dagger.
\end{gathered}
\]

Multiplication, with no dimension or quadratic premise, gives

\[
A^2=tA-D,\qquad Q^2=t^2I+3tA-D.
\]

For an independent pair, Delta>0 and D=Delta P_E, where P_E is the
orthogonal projection onto E=span_C{u,v}. This follows by expanding
P_E=W(W^dagger W)^{-1}W^dagger for W=[u v]. Even if trace balance t=0
is obtained, the complete-carrier result is therefore

\[
Q^2=-\Delta P_E.
\]

English: the square is the desired scalar on the generated pair plane. The
same scalar on the complete carrier requires the actual return to force
P_E=I. This is the remaining term in the calculation, not an exhaustion
assumption to add to the datum. `IntrinsicGeneratorRecursion.pairStep_generator`
and `recursive_generator` preserve the same Q on successive generated pair
steps; repeating those identities does not remove this projector.
Determinant one on the homogeneous carrier does not independently set t=0:
its distinguished-line block compensates the trace. Determinant one of the
same tangent flow would set t=0, but that is a different calculated character.

There is an explicit way the projector would be eliminated. If the actual
return is calculated as R=aI+bQ, with a,b real, then trace balance gives

\[
R^\dagger R=a^2I+b^2\Delta P_E.
\]

Exact return, b nonzero and Delta>0 then force P_E=I: restriction to the
nonzero space E fixes a^2+b^2 Delta=1, whereas a nonzero orthogonal complement
would force a^2=1. The existing backwards-return theorem implements this
kind of cancellation, but its actual two-term return formula is not yet
supplied by the reproductive construction. A unitary return with actual
skew part bQ instead gives H^2=I-b^2 Delta P_E for its Hermitian part H, so
the two-term formula cannot be replaced merely by the existing Gram identity.

Two further source constructions were checked. The moving-anchor bracket in
the parent `anchor-response-transport.tex` computes the intrinsic tangent
commutator (up to its prescribed sign) while distinguishing that transport
from the section successor. The equal-contrast dual return in
`dual-and-restricted-realizations.tex` computes a scalar square on a relative
horizontal Hom space; its matching condition is proposed and that space is
not identified with the full tangent first-jet carrier. Finally, its
determinant-based companion vector completes a pair in C^2, but the
dimension-independent construction produces an (n-1)-vector. Using that
already complete pair to select dimension two would assume the relevant
dimension step. None of these computations supplies the missing actual
two-term identity or a scalar complete-carrier acceleration here.

October 4, subsequent attempt to derive the quadratic from the actual return:
the required scalar quadratic has not yet been derived. Differentiating the
same represented return gives a precise second-order identity. For a twice
differentiable carrier curve R with R(0)=I and exact local kernel return,

\[
\begin{aligned}
R(t)^\dagger R(t)&=I,\\
R'(0)^\dagger+R'(0)&=0,\\
R''(0)^\dagger+2R'(0)^\dagger R'(0)+R''(0)&=0,\\
\operatorname{Herm}\bigl(R''(0)\bigr)&=R'(0)^2.
\end{aligned}
\]

English: exact return determines the Hermitian acceleration from the square
of its own derivative. There is no independently supplied generator in this
formula. To obtain a common nonzero scalar square, the actual acceleration
must now be calculated as that scalar on the same carrier. If R is the
exponential of its generator, its acceleration is already that generator's
square; substituting this only reproduces the displayed identity. The
semigroup recursion does not supply a new scalar equation by that step.
At a nonidentity base return, no chosen reset is required. Use its inverse,
already fixed by exactness, to express both derivatives in the same frame:

\[
\begin{aligned}
Q&=R(0)^\dagger R'(0),\\
Q^\dagger&=-Q,\\
\operatorname{Herm}\bigl(R(0)^\dagger R''(0)\bigr)&=Q^2.
\end{aligned}
\]

The differentiability in this calculation concerns the represented return
curve, not an additional differentiability requirement on the datum's whole
state. This is a conditional carrier calculation: the curve is not yet
constructed from `ClosureProposal.successor`, nor is its relative velocity
identified with `CommutatorSelection.tangentGenerator`.
[KernelReturnAcceleration.lean](../../Drk/Papers/NoFreeParameters/KernelReturnAcceleration.lean)
now proves these identities, including the nonidentity-base form. Both
regression examples passed: a reparameterized return with an additional skew
acceleration term, and a return with a nonidentity unitary base. Its four
public theorems use only Lean's standard axioms. This verifies the displayed
conditional identity, not the required scalar quadratic or unconditional
dimension selection.

The symmetry audit does not yet supply scalarity either. `KernelCarriage`
transfers kernel-comparison symmetries, while `IntrinsicGeneratorRecursion`
proves Q(Uu,Uv)=U Q(u,v) U^dagger. This covariance transforms the pair as
well as the operator; it does not say that the acceleration at the original
state commutes with every unitary symmetry. One possible calculation would
show that its Hermitian acceleration depends only on the maintained kernel
and basepoint, with the additional state dependence cancelling. This has not
been proved or added as a datum requirement.

The source audit distinguishes the following calculated objects:

| Calculated object | Actual polynomial or return | What the source connects |
| --- | --- | --- |
| The section operator P_K from exact integral reproduction | P_K^2=P_K | `generated-operators.tex`, equations `section-operator` and `operator-kernel-composition`. |
| The candidate whole-state action (K,a) -> (K,P_K a) | On a predecessor-closed domain, P_K a=a | `section-state-candidate.tex`, equations `sec-candidate` and `sec-predecessors`; this candidate is not asserted to be the full datum. `SectionRecursion` already formalizes this consequence. |
| The kernel/contact-generated Reeb response | Q_geom= kappa J and Q_geom^2=-kappa^2 I | `paired-section-response.tex`, equation `pair-geometric-generator`; the source explicitly leaves its equality with the whole-state generator unproved. |
| The full tangent commutator | Q=A+trace(A)I, A=uv^dagger-vu^dagger | `anchor-response-transport.tex`, equation `anchor-isotropy-matrix`, and the existing `CommutatorSelection` calculation. |

The first three source files are also in the frozen September 23 working
sources. The anchor-transport calculation is in the later parent manuscript.
The Reeb response acts on its calculated geometric horizontal space. Its
quadratic is not thereby an equation on the full first-jet carrier of the
single-pair tangent commutator. In particular,
`CentralBracketObstruction.central_phase_ne_tangentGenerator` already proves
that a nonzero scalar complex rotation cannot equal that full single-pair
matrix in complex dimension at least two. This rules out one incorrect
identification, not every possible representation or restricted-carrier
connection.

There is an alternative with no second derivatives: a calculated required
event acting by the same Q (up to a fixed nonzero real coefficient) gives its
quadratic immediately from the event's Gram identity and Q's proved skewness.
`RecursiveDefectSelection.dimension_two_of_admitted_quarter_test` already
implements that endpoint, with exactness also proving Q nonzero. No existing
source calculation yet supplies its actual-output formula. Likewise, the
actual produced-state derivative preserves the maintained metric, but the
current single-variation `hidentify` does not identify that derivative with
the intrinsic time generator on every carrier vector. Neither of these
identifications is inserted into the datum as a new premise here.

The review traced exact recursive return, internal carriage, symmetry
transport, the actual response iteration, scalar balance, fixed metric and
measure, the intrinsic commutator, its kernel-jet carrier, and the existing
dimension and C7 endpoints. Two simplifications are now formalized in Lean:

1. Exact return makes any fixed readout of the actual returned kernel locally
   constant along an admitted family, at every future event. Regularity of
   that family, readout or successor need not be supplied.
2. In every complex dimension greater than two, the full intrinsic pair
   generator has a nonzero quadratic residual on one first kernel jet, at one
   evaluation point. A finite return, horizontal covariance, determinant-one
   flow and C7 are not inputs to this obstruction.

Here is what these statements say, keeping the same K, whole state Sigma and
actual successor F throughout. Write first(T_K(Sigma)) for the kernel component
of the existing action; this introduces no new kernel object.

\[
\begin{gathered}
\operatorname{Admitted}(\Sigma)
\Longrightarrow
\forall j\in\mathbb N:\quad T_K(F^j\Sigma)=(K,F^{j+1}\Sigma),\\
\left[\forall t\text{ sufficiently near }t_0:\
\operatorname{Admitted}(\Sigma(t))\right]
\Longrightarrow
\left.\frac{d}{dt}\rho\bigl(
\operatorname{first}(T_K(F^j\Sigma(t)))\bigr)\right|_{t=t_0}=0.
\end{gathered}
\]

English: the whole state can change, while every fixed kernel readout rho
returns the same value. The derivative exists because the composite is
locally constant. rho may be a fixed evaluation of K, or any other fixed
readout. A varying readout or moving evaluation arguments require their own
chain-rule terms; they are not asserted to have zero derivative here.

[RecursiveReadout.lean](../../Drk/Papers/DistinguishedReproducingKernel/RecursiveReadout.lean)
proves both statements from the existing recursive branch. In particular,
`nonzero_orbit_kernel_readout_derivative_excludes_admission` connects an
independently calculated nonzero derivative of this same readout to a
contradiction. The new interface needs neither ambient open admission nor
whole-state differentiability, an independent level-set identity, a period,
or any matrix form of the return.

For the dimension side, retain the full calculated generator

\[
A=uv^\dagger-vu^\dagger,\qquad Q=A+\operatorname{tr}(A)I.
\]

The existing matrix theorem proves

\[
c\ne0\ \land\ Q^2=cI\quad\Longrightarrow\quad n\le2.
\]

Its first-jet version uses the injective jet map already differentiated from
the signed kernel. Let J_p(x) denote that existing first jet and G_Q the
computed geometric section generator. The new direct contrapositive is

\[
\begin{gathered}
n>2,\quad p\ne0,\quad c\in\mathbb R\setminus\{0\}\\
\Longrightarrow\quad
\exists x,z:\quad
\bigl(G_Q^2J_p(x)-cJ_p(x)\bigr)(z)\ne0.
\end{gathered}
\]

English: one kernel-jet direction and one evaluation detect failure of a
common nonzero scalar square. This holds for every pair u,v in the indicated
dimension. [DirectJetObstruction.lean](../../Drk/Papers/NoFreeParameters/DirectJetObstruction.lean)
also specializes to the canonical degree p=n+1. This is a proved quadratic
jet residual; it has not been relabeled as a defect of the actual output K.
The local theorem puts z in every positive ball for the finite function-space
norm. Thus the obstruction is detectable arbitrarily close to the chart
origin, rather than only at a distant evaluation point. This does not assert
that a label direction x is an admitted whole-state variation.

There is also a weaker finite-return endpoint than the earlier two-term
formula. Compute the existing parts of the same return R:

\[
H=(R+R^\dagger)/2,\qquad S=(R-R^\dagger)/2.
\]

`ReturnObstructionUnion.dimension_two_of_local_return_and_selfPart_square`
uses local exact canonical-kernel return and the two construction identities

\[
S=bQ,\quad H^2=aI,\quad b\ne0,\quad a\ne1
\]

to derive

\[
H^2-S^2=I
\quad\Longrightarrow\quad
Q^2=\frac{a-1}{b^2}I
\quad\Longrightarrow\quad n=2\quad(n\ge2).
\]

English: only the square of the self-adjoint part needs to be scalar. The
theorem does not require the self-adjoint part itself to be scalar or the
return to have the earlier two-term form. The identities S=bQ and H^2=aI
remain explicit construction hypotheses of this endpoint; the present
review has not derived them from the full joint construction.

The dependency audit distinguishes existing suppliers from the construction
calculation still needed.

| Item | Existing supplier and scope |
| --- | --- |
| Exact return, renewed admission, predecessor, recursive history | `Closure`, `History`; these are already supplied by the branch and are not requested again. |
| K inside Sigma and preservation of its evaluation symmetries | `KernelCarriage`; these concern the same carried kernel. They do not construct every proposed whole-state variation. |
| Fixed kernel readout has zero derivative at every future event | **New BRIDGE:** `RecursiveReadout`; no added regularity premise. |
| Calculated first jets and their geometric intertwining | `KernelJetCarrier`, `KernelSectionTransport`, `KernelJetGenerator`; injectivity and intertwining are proved. |
| Full finite projective kernel and section transport in a chart | **New BRIDGE:** `ProjectiveKernelTransport`; calculated endpoint fiber factors and the existing tangent/stabilizer specialization. |
| One quadratic jet residual in every n>2 | **New ALTERNATIVE:** `DirectJetObstruction`; no finite R, covariance, trace balance, determinant condition or C7. |
| Scalar square of the self-adjoint part suffices | **New ALTERNATIVE:** `ReturnObstructionUnion.dimension_two_of_local_return_and_selfPart_square`; weakens the finite-return route, with the two actual-part identities explicit. |
| Actual nonzero output defect contradicts admission | `RecursiveDefectSelection`; one required future event is sufficient. |
| Actual nonzero derivative contradicts admitted variation | `RecursiveResponse`, and the simpler new `RecursiveReadout` route. |
| Common nonzero quadratic on the first-jet carrier from the joint construction | **Open:** the existing scalar-return supplier assumes a two-term return; the mixed-kernel calculation supplies a different quadratic. |
| Identification of the new residual with a forbidden actual output response | **Open alternative:** no existing supplier establishes this identity along an admitted family. It is not a new datum axiom. |

The unsuccessful connection is specific. `KernelMixedResponse` computes a
matrix M for a mixed derivative of K and proves its transport identity

\[
M(Rz,Rw)=R\,M(z,w)R^\dagger.
\]

This equation transports M under the kernel-preserving return R. It does
not establish a Gram identity for M. Consequently the calculated polynomial
for M cannot be substituted for the return's Gram equation or for Q^2=cI.
The calculated self-adjoint part of M retains a symmetric dyad, and its skew
part retains the computed central remainder. Neither can be discarded when
attempting the new, weaker actual-return endpoint.
Likewise, `ConjunctiveReturn.generated_algebra_dimension` consumes the nonzero
quadratic; it is not an independent supplier of it. Its earlier supplier
`scalar_consequences_of_joint_return` consumes exact return of a specified
two-term map. Reusing that result does not yet remove the formula premise.

The recursive constraint identity remains useful:

\[
V_\Sigma=\ker C_\Sigma\cap(DF_\Sigma)^{-1}V_{F\Sigma}.
\]

`RecursiveConstraintLoop` proves this equality and its two-event unfolding,
and proves by induction that any family satisfying the current test and
renewal lies in V. These theorems use the actual successor. They do not yet
compute the test C from the intrinsic pair or calculate the size of that
intersection. A half-turn, frozen whole state or two-cycle is unnecessary
for the new readout contradiction.

Thus the shortest remaining task is a calculation within the given joint
construction: either derive the common nonzero quadratic on its first jets,
or show that one of the calculated higher-dimensional residuals violates an
actual required event or variation. In the second route, only one witness is
needed; full response exhaustion and detection of every extra direction are
unnecessary. It is not necessary to reconstruct every finite return first.

The matrix endpoint gives n≤2; its existing n=2 specialization assumes the
complex candidate has n≥2. Excluding n=1 through the actual horizontal
response, classifying the other rank-one families, and realizing the full
datum in the surviving candidate remain separate scopes. The new obstruction
does not silently settle those by its indexing. The abstract `Requirements`
and `C7FromFullConjunction` definitions still have no complete instantiation;
they are optional bookkeeping, not required gates for a direct contradiction.
The partial `ClosureProposal` is not substituted for the full joint datum.

October 4, follow-up review of admission and symmetry: the author's intended
carriage is geometric throughout Sigma, not merely storage of an unrelated
kernel object. The present `KernelCarriage` interface reads the internal K
and proves equality with the maintained K. Its `symmetry_iff` consequently
preserves the entire comparison-symmetry set, at every point of its evaluation
domain and at every admitted successor. It does not weaken that set to a
chosen subgroup. The extent to which this evaluation domain represents the
whole geometry of Sigma remains part of the realization to connect.

For the explicit canonical kernels and linear matrix transformations, the
local-to-global kernel-symmetry step is already closed by composing
`KernelReturnRigidity.unitary_of_local_kernel_return` with
`KernelReturnRigidity.kernel_return_iff_unitary`:

\[
\bigl[K(Rz,Rw)=K(z,w)\text{ locally near }(0,0)\bigr]
\Longrightarrow R^\dagger R=I
\Longrightarrow\forall z,w:\ K(Rz,Rw)=K(z,w).
\]

No extra analyticity assumption is needed for that calculated kernel route.
It should not be recorded as an open global-symmetry requirement. For a more
general analytic realization, mathlib's
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` supplies continuation of
a local identity on a connected domain. Continuation extends each established
symmetry across the domain; it does not supply additional group elements for
which no local identity has been established.

If a whole-state compatibility identity is needed, there is already a useful
faithfulness supplier: `KernelGeometryMeasure.state_eq_of_section_eq` proves
that equal sections imply equal admitted states when those sections determine
the whole admitted-state metric. No separate injectivity axiom is needed in
that realization. The existing `Analytic.Realizes` interface concerns limits
of allowed presentations, not power-series analyticity of whole-state maps.
The covering theorem similarly uses an already globally kernel-preserving
complete copy; it is not an analytic-continuation theorem for a local germ.
This discussion changes no admission definition or theorem hypothesis.

October 4, clarification of local and global symmetry: a global symmetry can
move one local region of Sigma to another. It need not preserve each region
separately or fix the evolving content in that region. If G acts on the whole
geometry, the subgroup preserving a particular region U may be smaller than
G, even though the full action is defined on Sigma. Thus local components
may display different parts of the symmetry at one reproductive event,
while their relations realize the same global kernel symmetry. This is
consistent with exact K at every event and with an evolving whole state.
It does not require F(Sigma)=Sigma or a period for the whole state.

There is a concrete conditional calculation for the author's opposite-sign
proposal. If the SELF-ADJOINT PART OF THE ACTUAL RETURN has two orthogonal
sectors with eigenvalues +h and -h, write its orthogonal projection as P:

\[
P^2=P=P^\dagger,\qquad H=h(2P-I)
\quad\Longrightarrow\quad H^2=h^2I.
\]

The already proved Gram balance then gives

\[
S^2=(h^2-1)I;
\qquad h=\tfrac12\ \Longrightarrow\ S^2=-\tfrac34I.
\]

Thus opposite signs are compatible with the new weaker endpoint: it asks
for a common square, not a common scalar value of H. If the same S is the
calculated bQ with b nonzero, the existing endpoint gives the dimension
bound. This paragraph records conditional algebra, not a new datum premise
or a proved identification of local content with H. The density-mode
eigenvalues and carrier weights in the papers are not silently substituted
for eigenvalues of this actual return operator.
Nor does this calculation establish determinant one for that finite R.
In complex dimension two, imposing unitarity and det(R)=1 on the same
matrix makes H scalar, so two distinct nonzero opposite eigenvalues of H
would be incompatible with that additional identity. Local content signs,
generator-flow determinants and eigenvalues of the finite return must
therefore be connected by their actual calculations, not identified by name.

The global claim concerns compatible transformations between regions, not
merely a list of local symmetry labels. For a scalar kernel and a global
comparison symmetry g, the relation compares both endpoints:

\[
K(gx,gy)=K(x,y),\qquad gU\text{ need not equal }U.
\]

For the canonical line-valued kernel, this equality uses its prescribed
fiber transport; local scalar coefficients need not be identical in
different frames. The current projective-transport calculation below keeps
those factors explicit. These are coordinate identifications of the same
kernel, not a freely chosen scalar correction to a failed return.

The compact-dual manuscript supplies a concrete calculation of those local
representatives. Write a carrier transformation and its affine action as

\[
g=\begin{pmatrix}A&b\\c&d\end{pmatrix},\qquad
d_g(z)=cz+d,\qquad
\phi_g(z)=\frac{Az+b}{d_g(z)}.
\]

Preservation of the homogeneous Hermitian form gives, on the indicated
affine charts,

\[
1\mathbin{\pm}\langle\phi_g(z),\phi_g(w)\rangle
=\frac{1\mathbin{\pm}\langle z,w\rangle}
       {d_g(z)\overline{d_g(w)}}.
\]

For the same signed kernels, the exact identities are therefore

\[
\begin{aligned}
d_g(z)^p\overline{d_g(w)^p}\,
K_+(\phi_g(z),\phi_g(w))&=K_+(z,w),\\
d_g(z)^{-p}\overline{d_g(w)^{-p}}\,
K_-(\phi_g(z),\phi_g(w))&=K_-(z,w).
\end{aligned}
\]

English: the local coefficient changes by exactly the endpoint fiber factors
prescribed by the carrier action. Including those factors preserves the same
section-valued kernel. At the stabilizer g=diag(A,lambda), its coordinate
action is the existing tangent map lambda^(-1) A. At canonical degree p=n+1,
the determinant relation already calculated in `IntrinsicDeterminantLine`
identifies the corresponding line character. The full projective action
moves a base kernel section and its jets to a new base; the old fixed-origin
jet action is its stabilizer specialization.

For the noncompact ball, the denominator cannot vanish under a transformation
preserving its homogeneous form. On the compact dual it can vanish in one
affine chart: that means the image belongs to another chart, not that the
kernel failed. The geometric metric, volume and section pairing are the
invariant objects. The scalar density in a coordinate integral may transform
with its chart and fiber factors; it is not an independently adjusted measure.
These observations follow from the actual homogeneous and section formulas
in the publication draft's `compact-dual.tex`, `geometric-generators.tex` and
`quantum-kernel.tex`. They hold in arbitrary dimension and do not by themselves
supply the single-pair quadratic or select n=2.

[ProjectiveKernelTransport.lean](../../Drk/Papers/NoFreeParameters/ProjectiveKernelTransport.lean)
now proves the finite carrier reconstruction, signed base and kernel
transformation, exact weighted covariance, section pullback, and the existing
stabilizer/tangent and determinant-character specializations. The finite
kernel calculation uses preservation of the given homogeneous form and
nonzero chart denominators; determinant one is needed only for its stated
determinant-character identification. It does not assume dimension two or
alter DRK admission. Source compilation, its nine focused theorem dependency
reports and moving-chart examples, and the integrated `make check` all passed.
Denominator nonvanishing on the geometric ball, global manifold/chart
assembly and the Chern connection are not new theorems of this module.

The author has also proposed replacing one-event exactness by a finite
return. Whether that means exact recovery of K after several events or a
finite, well-defined output at each event is still being clarified. No
core datum definition has been changed. In particular, the local/global
distinction above alone does not require weakening exact kernel return.
If exact recovery is instead required only after N events, the new fixed-readout
stationarity theorem applies to that N-event return once its exactness is
established. It cannot automatically be applied to each intermediate event.
The corresponding obstruction calculation would then have to test that same
composite return. This is a consequence to review for the proposed variant,
not a change already made to the selection argument.

October 4, clarification of C2 and C3: the author means the complex carrier
C^3 and its local complex tangent C^2, not a cyclic group of order three.
At a represented line L in V, the intrinsic tangent is Hom(L,V/L).
Consequently dim_C(V)=3 gives dim_C(T_L)=2. These are not independently
chosen geometries or unrelated carrier objects. `IntrinsicDeterminantLine`
already calculates this Hom action in coordinates for a general carrier of
dimension n+1, and `ProjectiveKernelTransport` now connects its finite affine
action to that same tangent action. A proof that the complete intrinsic
carrier must have dimension three would therefore select n=2 through the
existing connection. The remaining source audit concerns that necessity of
carrier dimension three; the C^2-to-C^3 relationship itself is not an open
bridge. No temporal order-three requirement is inferred from this notation.

The source audit found that the common-origin draft starts with su(2,1) and
su(3) in `compact-dual.tex`, then introduces their common three-dimensional
carrier. Likewise `CH2LieCommutators` sets `Mat` to Fin 3 matrices and
`Tangent` to Fin 2 vectors. Those calculations verify the chosen carrier
and its tangent; they do not independently derive its rank from reproduction.
The existing single-pair nonzero-quadratic theorem can already be read as a
carrier bound: n<=2 means n+1<=3, with the candidate lower bound giving
carrier dimension three. Thus changing from tangent language to carrier
language introduces no extra selection hypothesis, but also does not remove
the need to use the actual return in the argument. The subsequent shared
return connection at the top of this document supplies the quadratic directly
from that construction's actual kernel output; it is no longer an open
calculation on that path. Necessity of the defining action for every full-datum
realization is a separate question.
More specifically, `QuadraticCommutatorSelection.dimension_le_two` derives
nonsingularity of the pair block from the nonzero quadratic and then proves
span{u,v}=the complete tangent carrier. Adding the represented line gives
the complete homogeneous carrier. Identification of that generated carrier
with the complete one is therefore already a conclusion of this route;
it should not be requested as a separate exhaustion or identification input.

October 4, follow-up audit of two- and three-event proofs: a proof may use
several successive reproductions without requiring Sigma to be periodic.
`History.orbit_output` already supplies exact K at every event, and
`RecursiveConstraintLoop.constraintSpace_two_steps` keeps the later tests
at their actual produced states. `IntrinsicGeneratorRecursion.pairStep_generator`
also computes regeneration of Q from its moved pair; `pairStep_add` and
`pairStep_iterate` genuinely connect repeated pair evaluation to accumulated
flow time. This last construction has not been identified with the whole
DRK successor.

The candidate calculation distinguishes an order-two tangent half-return
from an order-three central lift. Its central carrier generator is

\[
Z=\operatorname{diag}(i/3,i/3,-2i/3),\qquad
e^{tZ}=\operatorname{diag}(e^{it/3},e^{it/3},e^{-2it/3}).
\]

The induced tangent action is e^(it) I_2. At t=pi it is -I_2; at t=2pi it
is I_2, while the lifted carrier is a scalar cube root of unity. These are
different representation periods. They are not yet equations for two and
three applications of `P.successor`. Likewise the 1/2 compact density-mode
eigenvalue and the 2/3 matrix moment in the working operator calculation
are not temporal periods. The candidate's ranks two and three cannot be
silently assumed in a dimension-selection argument.

The following algebraic reduction records a useful mixed-cycle calculation;
it is not a new proved DRK endpoint. For the same actual successor F and
the same complex readout g, calculate factors r_2 and r_3 with

\[
g(F^2\Sigma)=r_2(\Sigma)g(\Sigma),\qquad
g(F^3\Sigma)=r_3(\Sigma)g(\Sigma)
\]

at every required event. The two-step equation at F Sigma gives

\[
r_2(F\Sigma)g(F\Sigma)=r_3(\Sigma)g(\Sigma).
\]

Comparing three two-step blocks with two three-step blocks, a nonzero
g(Sigma) forces

\[
r_2(F^4\Sigma)r_2(F^2\Sigma)r_2(\Sigma)
=r_3(F^3\Sigma)r_3(\Sigma).
\]

English: the two descriptions of the same six-event result must agree.
Both the states and factors may change. For a fixed readout of the maintained
kernel, exact return already gives factor one at every step; that comparison
adds information only when the construction independently computes the
factors of a relevant coupled response. The source fractions have not yet
provided those actual-event equations.

There is also a possible two-/three-event weakening of the self-square route.
Transport each event's Gram identity to the initial carrier. If its calculated
skew part is b_j Q_j and Q_j is the transported same Q, those equations read

\[
A_j-b_j^2Q^2=I,
\qquad A_j=P_j^\dagger H(R_j)^2P_j,
\]

where P_j is the actual accumulated carrier transport. A separately computed
cross-event identity sum_j lambda_j A_j=nu I would then give

\[
Q^2=\frac{\nu-\sum_j\lambda_j}{\sum_j\lambda_j b_j^2}I
\]

when the denominator is nonzero. A nonzero numerator supplies the existing
dimension theorem. This could avoid asking for a scalar self-square at any
individual event. The cross-event identity must be calculated, not inserted
as a new datum clause. The existing covariance equations only conjugate M
and Q, and hence conjugate Q^2; they preserve scalar-square status rather
than establish it. These cycle reductions are possible calculation targets,
not a claim that the half-/third-turn route now closes selection.

October 4, author's clarification of the proof target: the datum is a
simultaneous recursive fixed point. The maintained kernel, generated action,
admitted whole states and renewed return must satisfy one closed loop. There
is no prescribed starting point or linear order of construction. Dimension
and the form of R are to be solved for together. The conditional results below
record verified parts of that joint problem; their presentation order is not
an additional requirement on a solution, and this clarification does not
change their currently checked hypotheses or assert that selection is closed.

October 4, scalar and pair terms calculated from the explicit signed kernel:
[KernelMixedResponse.lean](../../Drk/Papers/NoFreeParameters/KernelMixedResponse.lean)
differentiates the existing `KernelJetCarrier.kernel` at arbitrary valid
evaluation points. In the current signed convention,

\[
q=\langle z,w\rangle,\quad D=1+\varepsilon q,\quad
K_\varepsilon(z,w)=D^{\varepsilon p},\qquad p\geq2.
\]

The negative branch is the normalized ball Bergman expression when p=n+1;
the positive branch is the compact polynomial section kernel. The first
label response and its mixed derivative are proved, rather than supplied
with differentiability premises. For real directional parameters,

\[
D_{z,u}D_{w,v}K_\varepsilon
=A(q)\langle u,v\rangle+B(q)\langle u,w\rangle\langle z,v\rangle,
\quad
A=pD^{\varepsilon p-1},\quad
B=p(p-\varepsilon)D^{\varepsilon p-2}.
\]

English: the actual mixed kernel response consists of a common scalar
pairing and one dyadic term built from the same evaluation pair. As an
operator on u, its matrix is A I+B z w†. This structure therefore has an
explicit kernel source; it was not chosen as a return ansatz. The only
negative-branch chart condition is D≠0, where the displayed rational kernel
is analytic. The coefficients can be complex off the diagonal.

October 4, direct calculation before the optional two-stage route:
`kernel_mixed_operator` now proves the matrix representation itself. Write
M=A I+B z w† for this calculated differential, q=⟨z,w⟩ and u=(B/2)z.
These are abbreviations of the same kernel coefficients and evaluation
points, not new independent datum objects. With the existing full intrinsic
generator Q(u,w)=u w†−w u†+tr(u w†−w u†)I, the direct identities are

\[
\operatorname{selfPart}(M)
=\operatorname{Re}(A)I+\tfrac{1}{2}(Bzw^\dagger+\overline B wz^\dagger),
\]

\[
\operatorname{skewPart}(M)
=Q(u,w)+i\operatorname{Im}(A-Bq)I.
\]

English: antisymmetrization recovers the pair formed from the original
evaluation points. The trace correction in the intrinsic generator is
retained, and its difference from the actual skew response is an explicitly
calculated central term. For a nonempty carrier,

\[
\operatorname{skewPart}(M)=Q(u,w)
\quad\Longleftrightarrow\quad\operatorname{Im}(A-Bq)=0.
\]

This equivalence concerns this natural pair. It neither excludes alternative
pair factorizations nor declares the displayed equality a new DRK axiom.
The signed kernel supplies the coefficient itself:

\[
A-Bq=p(1+\varepsilon q)^{\varepsilon p-2}
       \bigl(1+(2\varepsilon-p)q\bigr).
\]

The same calculation gives the exact quadratic

\[
(M-AI)\bigl(M-(A+Bq)I\bigr)=0.
\]

English: the scalar-plus-dyad response satisfies a computed quadratic with
complex, evaluation-dependent roots. This is not yet the scalar-square
quadratic of the nonzero skew generator required by the selection endpoint.

There is also a direct connection to exact kernel return:

\[
\bigl(\forall x,y:\ K(Rx,Ry)=K(x,y)\bigr)
\ \Longrightarrow\
M(Rz,Rw)=R\,M(z,w)R^\dagger.
\]

`mixed_transport_of_kernel_return` derives this from existing kernel
rigidity and the explicit coefficients. Thus transport of this mixed
response is proved, not supplied as an independent covariance assumption.
This is covariance of the calculated differential under the specified
kernel-preserving matrix; it is not the older, stronger common horizontal
action condition. It does not identify M with the finite return R.

| Lean theorem | Status and role |
| --- | --- |
| `kernel_mixed_operator` | **proved-conditional / BRIDGE**: derivative matrix from the explicit kernel; only the negative-branch analytic chart restriction is supplied. |
| `scalarDyad_selfPart`, `scalarDyad_skewPart` | **proved / BRIDGE**: exact algebraic parts, including the symmetric dyad. |
| `kernel_mixed_skew_generator` | **proved / BRIDGE**: natural intrinsic pair plus the calculated central remainder. |
| `scalarDyad_skew_generator_iff` | **proved-conditional / BRIDGE**: exact criterion for that natural-pair identification on a nonempty carrier. |
| `kernel_central_coefficient` | **proved-conditional / BRIDGE**: central coefficient evaluated from the signed kernel on its chart. |
| `scalarDyad_quadratic` | **proved / BRIDGE**: the mixed response's own quadratic, without a dimension assumption. |
| `mixed_transport_of_kernel_return` | **proved-conditional / BRIDGE**: exact kernel return implies mixed-response transport. |

For the finite-return reconstruction route, the **open** calculation concerns the actual finite
reproductive event on the first-jet carrier, including its coupling to the
whole state. The directly calculated M is a differential of the kernel;
the current proofs do not identify it with that finite event. In particular,
its symmetric dyad and central term cannot be discarded to obtain the
selection theorem's return form. No kernel normalization has been made.

The fallback audit found no existing two-stage supplier of those equations.
The recursive tests below renew actual response constraints, but their
unfolding does not calculate the reproductive event from this M. Under the
specified kernel-preserving matrix, q and the calculated coefficients are
unchanged, so repeating that transport alone cannot establish that a
nonzero central remainder vanishes. This is a statement about that computed
transport, not a counterexample to the full simultaneous datum. The two-stage
route remains available if an actual event equation requires it; no
half-turn or periodic-state condition has been added. Unconditional CH2
selection remains open.

October 4, two coupled reproductive stages:
[RecursiveConstraintLoop.lean](../../Drk/Papers/NoFreeParameters/RecursiveConstraintLoop.lean)
unfolds the existing recursive constraints using the already proved
`ClosureConnections.transport_cocycle`. Abbreviate the existing successor by
F, its existing response at Sigma by L_Sigma, and the existing recursive
constraint space for the specified test C by V_Sigma. These abbreviations
add no fields to the datum. The two-stage identity is

\[
v\in V_\Sigma\quad\Longleftrightarrow\quad
C_\Sigma v=0\ \land\
C_{F\Sigma}L_\Sigma v=0\ \land\
L_{F\Sigma}L_\Sigma v\in V_{F^2\Sigma}.
\]

English: the first event imposes its test; the produced response must pass
the next event's test; after both events, that transported response must
again satisfy the same full family of recursive constraints at the new
state. Both response factors belong to the actual produced history. Whole
states can evolve throughout. The identity requires no separate recurrence,
periodicity, scalar-pair or two-term assumption.

The one-stage equality also shows that this is a simultaneous fixed-point
description of a family of subspaces. Any family obeying its current test
and renewing itself through the actual response is contained in this full
recursive constraint family; `closed_family_le_constraintSpace` proves this
by induction. These identities do not assert that arbitrary tested variations
are admitted. The existing `variation_mem_recursiveConstraintSpace` supplies
the implication from actual admitted variations under its verified derivative
hypotheses. On the return-form route, the construction calculation still needed
is to show that these coupled tests force the scalar pair structure. A direct
dimension obstruction can bypass that route. Unfolding alone does not
identify the twice-transported test with the original test operator.

October 4, obstruction-union route: the requested target is to prove that
failure of the return formula forces at least one of the obstructions already
forbidden by the same joint recursive construction. In logical form,

\[
\neg\operatorname{ReturnForm}(R)
\ \Longrightarrow\ \bigvee_i O_i(R),\qquad
\operatorname{Datum}\ \Longrightarrow\ \bigwedge_i\neg O_i(R).
\]

The two implications together would force the return formula. The first is
the coverage claim to prove; it must not be inserted as a new datum clause.
The obstructions can depend on other parts of the same realization, suppressed
in the notation above. Their formulas and operators must refer to that same
realization before taking the union.

Recursion is available in proving this coverage; it is not itself circular
reasoning. `History.orbit_output` proves exact kernel return at every iterate
of the actual successor, with no premise that any return already has the
desired scalar pair form. One sufficient recursive contradiction route is

\[
\neg\operatorname{ReturnForm}(R_\Sigma)
\ \Longrightarrow\ \exists j\geq0:\
\operatorname{Defect}(T_K(F^j\Sigma)),
\qquad F=P.\operatorname{successor}.
\]

Here the implication must be proved using the simultaneous constraints on
that same construction; it is not a new admission condition.
`future_output_defect_excludes_admission` already excludes such a witness
anywhere in an admitted history. The label j=0 selects an arbitrary event
for inspection, not a privileged beginning of reproduction. This is a
sufficient route; a proof may also use an obstruction to an allowed analytic
presentation of the whole history. What is not yet established is the
coverage calculation that rules out scalar-pair failure by one of these
routes. Reusing an Euler-return theorem whose hypotheses already include
the desired form does not, by itself, provide that calculation.

[ReturnObstructionUnion.lean](../../Drk/Papers/NoFreeParameters/ReturnObstructionUnion.lean)
establishes exhaustive coverage of the **canonical-kernel defect component**
for an arbitrary matrix R. With H and S calculated from R as below, and
nonzero kernel degree,

\[
\begin{gathered}
H=(R+R^\dagger)/2,\qquad S=(R-R^\dagger)/2,\\
R^\dagger R=I
\quad\Longleftrightarrow\quad
(HS=SH)\ \land\ (H^2-S^2=I),\\
\exists z,w:\ K(Rz,Rw)\ne K(z,w)
\quad\Longleftrightarrow\quad
(HS\ne SH)\ \lor\ (H^2-S^2\ne I).
\end{gathered}
\]

The local version finds such a defect inside any positive test ball.
`RecursiveDefectSelection.future_parts_failure_excludes_admission` connects
either failure to one actual future output. Its companion
`parts_constraints_of_admitted_future_output` derives both equations
simultaneously from exact recursive admission and that output's calculated
local evaluation formula. These results do not assume a two-term return,
a scalar Hermitian part, a single-pair generator, or dimension two.
H and S are calculated from the same R, not additional independently chosen
data. Both equations are used together. Their equivalence to the Gram
identity is proved in both directions; neither equation states that H is a
scalar multiple of I or identifies S with the intrinsic pair generator.

The other existing exclusions concern actual scalar/determinant output
defects (`DeterminantConnections`), incompatible or missing allowed-presentation
limits (`Analytic`), improper returned carriage (`Closure`), incompatible
fixed-measure reproduction (`FixedMeasure`), failed actual recursive
response constraints (`RecursiveResponse`), and failed absorption under its
specified response construction (`JointResponse`). Each applies with its
existing construction hypotheses. None is silently made applicable to an
unidentified return or response by putting it in a disjunction.

**Remaining coverage for the return-form route:** `IntrinsicGeneratorRecovery.twoTerm_iff_recovered_pairBlock`
characterizes the formula for specified coefficients. For a fixed intrinsic
pair u,v with nonzero full generator Q, forcing a nontrivial formula requires

\[
\exists a,b\in\mathbb R:\quad b\ne0\ \land\ H=aI\ \land\
\operatorname{traceReduced}(S)=b(uv^\dagger-vu^\dagger).
\]

The existing exclusions have not yet proved that failure of this existence statement
forces a member of the full obstruction union. The Gram equations are one
component of the full conjunction; satisfying them alone is not asserted to
give an admitted DRK realization. In particular, this update does not assert
that a solution of the full datum can lack the scalar pair structure.
The source bridge also retains
the evaluated-output formula for the actual arbitrary R; it derives no
identification of an unspecified state action with R. Thus this update proves
and connects one component of the union; unconditional DRK-to-return-form
coverage and CH2 selection remain open. Existing dimension-obstruction proofs
are retained intact.

October 4, the direct one-defect connection:
[RecursiveDefectSelection.lean](../../Drk/Papers/NoFreeParameters/RecursiveDefectSelection.lean)
connects a single computed kernel defect to the actual recursive history.
It does not require the entire successor-state action to equal a matrix
transport. Here F is the existing produced-state update, `P.successor`.
For one admitted initial state and one future output, the logic is

\[
\begin{gathered}
\Sigma\in D,\qquad T_K(F^j\Sigma)=(k,\Sigma'),\\
\text{recursive exactness}\ \Longrightarrow\ k=K,\\
\exists z,w:\ \operatorname{eval}(k,z,w)\ne\operatorname{eval}(K,z,w)
\ \Longrightarrow\ \bot.
\end{gathered}
\]

English: one unequal kernel value at one required event rejects that
history. No injectivity of the evaluator is necessary. The kernel arguments
z,w are evaluation points, not whole states requiring separate admission.
The produced whole state may change. To exclude an entire branch from a
defect supplier, the proof uses the branch's nonemptiness to obtain an
actually admitted initial state; a failed unadmitted input is insufficient.

`dimension_two_of_admitted_future_test` now feeds the existing calculated
higher-dimensional defect directly into this contradiction. It requires an
evaluated-output formula only on a small ball at one future event:

\[
\begin{gathered}
Q=uv^\dagger-vu^\dagger+\operatorname{tr}(uv^\dagger-vu^\dagger)I,
\quad R=aI+bQ,\quad a,b\in\mathbb R,\ b\ne0,\ Q\ne0,\\
\operatorname{eval}(K,z,w)=K_n(z,w),\qquad
\operatorname{eval}(k,z,w)=K_n(Rz,Rw).
\end{gathered}
\]

English: for n>2, the existing theorem calculates a defect pair inside that
ball. The two evaluation identities make it a defect of the actual returned
kernel, contradicting recursive exactness. Hence n=2 within the candidate
range n≥2. No separate determinant condition, C7, trace balance, common
horizontal action, whole-state equality, or all-event return formula is
used. In the quarter-return specialization R=Q, exact kernel return also
derives Q≠0; nonvanishing is not an extra premise of that specialization.

The contradiction is connected and proved. Unconditional DRK selection is
still not established: the local formula for the actual returned kernel is
an explicit `houtput` input. The audit found no supplier of this calculation
in the current v2, parent, or v2-claude proofs. The older recursive theorem
receives it as `hgram`; its later Euler supplier depends on the quadratic
derived using that input. Those dependencies cannot supply the first
occurrence. This remaining task is a calculation of the actual DRK output,
not a need for more failing points or for every possible geometric motion
to fail.

October 3, connecting the recursive generator calculation:
[IntrinsicGeneratorRecursion.lean](../../Drk/Papers/NoFreeParameters/IntrinsicGeneratorRecursion.lean)
computes the update from the current displacement pair, then recomputes the
full generator from the produced pair:

\[
\begin{gathered}
A=uv^\dagger-vu^\dagger,\quad Q=A+\operatorname{tr}(A)I,
\quad U_t=e^{tQ},\\
(u',v')=(U_tu,U_tv),\qquad
Q(u',v')=U_tQ(u,v)U_t^\dagger=Q(u,v).
\end{gathered}
\]

English: this is a computed feedback loop. The returned pair generates the
same full Q; the generator is not held fixed by an independent assumption.
The pair update composes at added times, has the inverse update at negative
time, and its m-fold iterate equals the update at time mt. Every iteration
preserves the full explicit canonical kernel on arbitrary arguments z,w,
both at the next step and under the accumulated transport. The trace
correction is retained throughout. These are geometric pair and first-jet
calculations; identification with the full DRK whole-state action is not
asserted by defining this update.

The dependency audit found the older recursive selection theorem's first
two-term formula in `ConjunctiveReturn.joint_recursive_consequences`, whose
`hgram` input already evaluates `aI+bQ`. Its local-action connection in
`ClosureConnections` also receives that formula through `hact` and `hgram`.
The Euler exponential supplier consumes the resulting quadratic. Feeding
that supplier back into `hgram` would not derive the first occurrence.
The new recursive calculation above removes an independent assumption that
the evolving pair regenerates Q. It holds in every dimension, so that
regeneration alone does not establish the real two-term return formula.

[IntrinsicRecursionDiagnosticChecks.lean](../../checks/IntrinsicRecursionDiagnosticChecks.lean)
tests that inference on a dense full-generator CH3 example:

\[
u=(1,1,1),\quad v=-\frac{i}{6}(1,1,1),\qquad
Q=\frac{i}{3}\begin{pmatrix}4&1&1\\1&4&1\\1&1&4\end{pmatrix}.
\]

English: the same intrinsic formula computes this Q, including its nonzero
trace correction. Every off-diagonal entry is nonzero, and an explicit left
inverse proves that no nonzero response vector is killed. The entire
canonical kernel is returned exactly by its flow, and recomputation from
the evolving pair returns the same Q at every iteration. Nevertheless,
`Q²` is not scalar. Lean proves the direct consequence

\[
\forall t,a,b\in\mathbb R,\qquad
b\ne0\ \Longrightarrow\ e^{tQ}\ne aI+bQ.
\]

This example tests recursive geometric regeneration plus exact canonical
kernel return. It is not asserted to satisfy the complete co-determined DRK
datum. It shows that the recursive connection just proved does not by itself
remove higher powers generated by Q. To establish selection through the
two-term theorem, a further calculation of the full DRK action must supply
that form or exclude such flows. The calculation is not replaced by a new
datum clause, nor is the existing conditional selection result weakened.

October 3, recovering the full intrinsic generator backwards:
the generator under investigation is still

\[
A=uv^\dagger-vu^\dagger,\qquad Q=A+\operatorname{tr}(A)I.
\]

The trace contribution has not been dropped from the dimension theorem.
The separate common-phase calculation with `iI` is a support calculation;
it does not replace this full intrinsic generator.

[ReturnReconstruction.lean](../../Drk/Papers/NoFreeParameters/ReturnReconstruction.lean)
starts from the specified return matrix R and calculates

\[
H(R)=\frac{R+R^\dagger}{2},\qquad
S(R)=\frac{R-R^\dagger}{2},\qquad R=H(R)+S(R).
\]

English: H and S are read from the same R. They are not independently
chosen operators. H is self-adjoint and S is skew-adjoint. Exact local
kernel return supplies `RᴴR=I`; the calculated parts then commute and obey
`H²−S²=I`. The common two-term form is equivalent to `H=aI`. If the return
already has `R=aI+bQ`, with real b nonzero and Q skew, then `S=bQ` and
`Q=S/b`. This identifies the same Q within that return formula. A single
endpoint R does not, by itself, determine the infinitesimal generator of
an unspecified continuous flow.

[IntrinsicGeneratorRecovery.lean](../../Drk/Papers/NoFreeParameters/IntrinsicGeneratorRecovery.lean)
inverts the full trace correction:

\[
\operatorname{tr}(Q)=(n+1)\operatorname{tr}(A),\qquad
A=Q-\frac{\operatorname{tr}(Q)}{n+1}I.
\]

English: the original pair block is uniquely recoverable from the full
intrinsic tangent generator. Re-adding its trace contribution returns
exactly Q. Consequently the single-pair identity can be checked on this
computed matrix, without supplying a second unrelated generator.
For `H(R)=aI`, the recovered block of S is directly

\[
S(R)-\frac{\operatorname{tr}(S(R))}{n+1}I
=R-\frac{\operatorname{tr}(R)+a}{n+1}I.
\]

For the existing full return `R=aI+bQ`, this is exactly `bA`.
Thus the backwards route computes the relevant block from the actual R,
including the distinguished-line trace contribution. Exactness plus a
nonzero S, scalar H and a single-pair factorization of this recovered block
connect to the existing dimension theorem. These are equivalent tests of
the proposed construction; exact kernel symmetry alone is not asserted to
prove scalar H or that factorization. They must be obtained from the actual
DRK return construction to claim unconditional selection.

[IntrinsicTraceBalance.lean](../../Drk/Papers/NoFreeParameters/IntrinsicTraceBalance.lean)
now derives trace balance and determinant one from this same specified
nontrivial return. For every complex dimension `n≥2`, real `a,b`, and pair
`u,v`, the proved implication is

\[
\begin{gathered}
A=uv^\dagger-vu^\dagger,\quad Q=A+\operatorname{tr}(A)I,\quad
R=aI+bQ,\quad Q\ne0,\quad b\ne0,\\
K(Rz,Rw)=K(z,w)\ \text{locally at }(0,0)\\
\Longrightarrow n=2,\quad \operatorname{tr}Q=\operatorname{tr}A=0,
\quad Q=A,\quad \det R=1.
\end{gathered}
\]

English: the full generator first supplies the dimension result. In dimension
two, the characteristic identity then forces its trace to vanish; a
nonzero scalar single-pair generator is impossible. The pair trace vanishes
by the intrinsic trace relation, and the determinant of the same return is
one. These are results of the specified exact return, not separate inputs.
This does not yet establish that the actual DRK operation has that return
formula. A concrete check retains a nonzero trace term before imposing
exactness: `A=diag(i,0)` gives `Q=diag(2i,i)` and `trace(Q)=3i`, and the
backwards recovery returns exactly A.

The source audit also connects the earlier geometric common-phase formula
to the actual first jets in
[CommonPhaseReturn.lean](../../Drk/Papers/NoFreeParameters/CommonPhaseReturn.lean).
Its central generator is distinct from the full single-pair generator above:
[CentralBracketObstruction.lean](../../Drk/Papers/NoFreeParameters/CentralBracketObstruction.lean)
proves that a nonzero scalar matrix cannot equal `A+trace(A)I` for one pair
in complex dimension at least two. This is a check against substituting a
different known phase supplier into the intrinsic selection argument, not
a claim against the full DRK datum or its intended generator.

October 3 backwards reconstruction follow-up:
the proposed common return can now be tested directly against the canonical
kernel. The carrier quadratic need not be supplied independently in this
route. The identity of the actual DRK return with this construction remains
the working hypothesis being investigated.

[KernelReturnRigidity.lean](../../Drk/Papers/NoFreeParameters/KernelReturnRigidity.lean)
proves that exact equality of either chart kernel near the origin forces
`Rᴴ R = I`. The proof differentiates the same kernel and uses the already
proved injective first-jet map. Thus metric preservation is a consequence
here, not an added premise; kernel equality outside the chart is unnecessary.

[BackwardReturnSelection.lean](../../Drk/Papers/NoFreeParameters/BackwardReturnSelection.lean)
then proves the following conditional reconstruction. Write

\[
Q=uv^\dagger-vu^\dagger+
\operatorname{tr}(uv^\dagger-vu^\dagger)I,
\qquad R=aI+bQ,\qquad a,b\in\mathbb R.
\]

\[
\begin{gathered}
Q\ne0,\quad b\ne0,\quad
K(Rz,Rw)=K(z,w)\ \text{locally at }(0,0)\\
\Longrightarrow R^\dagger R=I
\Longrightarrow Q^2=\frac{a^2-1}{b^2}I\ne0
\Longrightarrow n\le2.
\end{gathered}
\]

English: one nontrivial common real two-term return of one tangent bracket,
if it exactly reproduces the same kernel, forces the quadratic on the
complete carrier. The existing algebraic theorem then rules out every
complex dimension above two. For the existing candidate range `n≥2`, the
conclusion is `n=2`. Neither determinant one, trace balance, horizontal
covariance, response exhaustion nor a quadratic on all sections is an input.
The cases `b=0` and `Q=0` are excluded explicitly because they can give an
identity return in every dimension. This does not require the whole state
to be unchanged or to change at every step.

The endpoint `dimension_two_of_kernel_and_jet_return` allows the return
formula to be stated on the actual first jets instead of supplied as a
matrix identity:

\[
\forall x,\qquad
\mathcal U_Rj(x)=a\,j(x)+b\,\mathcal G_Qj(x).
\]

English: the same coefficients apply to every first response. Injectivity
then identifies `R=aI+bQ`. This is the exact construction formula still to
derive for the actual DRK operation; it is not silently installed as a datum
clause. The quadratic is a result once that formula and kernel return hold.
The defect theorem also finds a witness arbitrarily close to the chart
origin for every higher-dimensional nontrivial return of this specified form.

**Diagnostic distinguishing the two return formulas.**
[BackwardReturnDiagnosticChecks.lean](../../checks/BackwardReturnDiagnosticChecks.lean)
uses the off-diagonal single bracket

\[
Q=\begin{pmatrix}0&1&0\\-1&0&0\\0&0&0\end{pmatrix},
\qquad Q^2=\operatorname{diag}(-1,-1,0).
\]

Its exponential preserves the full CH3 kernel exactly. The common two-term
quarter return is `R=Q`; it sends `z=(0,0,1/2)` to zero and changes
`K(z,z)=256/81` to `K(Rz,Rz)=1`. This is a directional kernel defect, not a
single global scalar multiple of K. The exact exponential retains the extra
fixed-sector term

\[
e^{tQ}=I+\sin t\,Q+(1-\cos t)Q^2
=\cos t\,I+\sin t\,Q+(1-\cos t)P_{\ker Q}.
\]

The matrix and the two kernel values are checked in Lean; this displayed
exponential decomposition explains them directly by the rotating block and
the fixed third coordinate. Here `P_{ker Q}=I+Q²`: the extra term is generated
by the same Q, not supplied by an independent generator. These powers still
act on first jets; they are not higher-degree kernel sections. This diagnostic
does not claim to instantiate the complete DRK datum. It shows why exact
exponential kernel return by itself cannot supply the common two-term formula. Existing recursive
balance proofs carry an actual return formula forward, but currently receive
that formula as input (`ConjunctiveReturn.joint_recursive_consequences` and
`ClosureConnections.joint_recursive_consequences_of_local_action`).

October 3 kernel-derived carrier and geometric intertwiner follow-up:
the three proposed geometric construction steps are now explicit Lean
calculations. This supersedes the earlier statement that the geometric
carrier map and its geometric intertwining were merely supplied inputs.
Identification with the complete DRK whole-state action is a separate claim
and is not asserted by these calculations.

**Step 1 — proved construction.**
[KernelJetCarrier.lean](../../Drk/Papers/NoFreeParameters/KernelJetCarrier.lean)
uses the fixed chart kernels

\[
K_+(z,w)=(1+z\cdot\overline w)^p,\qquad
K_-(z,w)=(1-z\cdot\overline w)^{-p},\qquad p=n+1.
\]

Both give the same pointwise first derivative in the section label:

\[
j(v)(z)=\left.\frac{d}{dt}K_\pm(z,tv)\right|_{t=0}
=p\,z\cdot\overline v.
\]

English: the carrier is the actual first response of the kernel. The map is
real-linear, conjugate-linear in the complex label, and injective for `p≠0`.
Thus every tangent direction is detected. Differentiability and injectivity
are proved from the formula. This is pointwise differentiation in the affine
chart; no norm differentiability in a completed section space is claimed.

**Step 2 — proved geometric transport.**
[KernelSectionTransport.lean](../../Drk/Papers/NoFreeParameters/KernelSectionTransport.lean)
computes pullback by `Uᴴ`. For unitary `U` this is inverse pullback, and

\[
K_\pm(Uz,Uw)=K_\pm(z,w),\qquad
\mathcal U_U k_w=k_{Uw},\qquad
\mathcal U_U j(v)=j(Uv).
\]

English: the same geometric action transports the kernel sections and their
first responses. The last two equations are calculated from the pairing,
not requested as transport hypotheses. The raw weighted section action is
`χ 𝒰_U` and still returns `χ j(Uv)`. The common character cancels in
`Hom(origin kernel-section line, first jets)` because postcomposition
contributes `χ` and inverse precomposition contributes `χ⁻¹`.
The source line is `span{k₀}`: its same character is proved by
`weighted_origin_section`. This is distinct from the ambient projective
line whose earlier character was called `λ`. No kernel is rescaled to
repair a defect. All these identities hold in arbitrary finite complex
dimension.

**Step 3 — proved infinitesimal intertwiner.**
[KernelJetGenerator.lean](../../Drk/Papers/NoFreeParameters/KernelJetGenerator.lean)
constructs `U(t)=exp(tq)` and differentiates the computed section transport:

\[
\mathcal G_qj(v)=j(qv).
\]

English: the geometric generator acts on the kernel-derived carrier exactly
as the coordinate generator. For a skew-Hermitian `q`, the flow is unitary
and preserves the kernel. Skewness is itself proved for the calculated
single tangent commutator, so it is not a separate premise on that branch.
The derivative is pointwise on the exhibited vectors; boundedness of a full
section generator is not imposed.

The intrinsic determinant-line characters are computed from the same flow:
`χ₊(t)=det U(t)` and `χ₋(t)=det U(t)⁻¹`. Their derivatives at zero are
`trace(q)` and `-trace(q)`. Consequently raw determinant-weighted first jets
have derivative `±trace(q) j(v) + j(qv)`. Differentiating the corresponding
relative Hom action gives `j(qv)` after the computed character cancellation.
These are specified determinant-line representation calculations, not an
assertion that the unspecified whole-state action uses either raw lift.

**Connection to selection — proved conditional, with narrower scope.**
The endpoint `dimension_two_of_jet_quadratic` uses

\[
q=uv^\dagger-vu^\dagger+
\operatorname{tr}(uv^\dagger-vu^\dagger)I,
\qquad
\forall x,\quad \mathcal G_q^2j(x)=c\,j(x),\quad
c\in\mathbb R\setminus\{0\}.
\]

English: if this single-bracket return has a nonzero scalar quadratic on
all of its first kernel responses, then `n≤2`; for the stated candidate
range `n≥2`, `n=2`. The carrier, its injectivity and its intertwining are now
calculated. The endpoint has no independent carrier map, algebra
representation, covariance, trace-balance or determinant-one premise. It
also does not impose the quadratic on every section of every degree.

The remaining DRK construction issue is whether its actual return selects
this single-bracket flow and has this quadratic on the complete first-jet
carrier. The geometric kernel supports other unitary flows; the transport
calculation alone does not select a bracket. The paper's quadratic on a
horizontal contact line cannot silently be used on the entire `n`-dimensional
first-jet carrier. That is a domain check, not a new DRK requirement.

**Full-section scope check — proved support.**
For unweighted geometric pullback, the origin section `k₀=1` has generator
zero. It therefore excludes a nonzero scalar quadratic on that whole
section action, already in dimension two. The existing source's degree
weights explain the same distinction. This is not a DRK counterexample,
and it is not a statement about every weighted lift. Earlier
`ScalarConclusions` theorems remain unchanged; their quadratic applies to
their entire declared `H`, whose intended realization must be checked before
applying them to a section space.

**Reusable differentiation support — proved support.**
[KernelJetTransport.lean](../../Drk/Papers/DistinguishedReproducingKernel/KernelJetTransport.lean)
ports the non-arithmetic section-core and derivative-transport arguments
from the parent RH work using only calculus and linear-space imports. It
proves recursively that section derivatives stay in the closed section
span and inherit the original section transport. Its vectorwise generator
lemma permits unbounded generators. No Selberg zero-location or classical
RH assertion is imported. The compact-dual operator construction in
[Bunke–Olbrich, §3.3](https://arxiv.org/pdf/dg-ga/9407013#page=16) motivates
working with the same geometric action; its analytic continuation and trace
theorem are not claimed as new Lean results here.

Validation: `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check` passed
with 3,108 build jobs, 44 check files and 619 axiom reports (36 new).
Only `propext`, `Classical.choice` and `Quot.sound` occurred. The exact
ball-family and matrix regressions also passed. Earlier proof sources
and checks remain unchanged. See the
[kernel-jet verification record](../../checks/kernel-jet-verification.json).

October 3 mechanical connection follow-up: an individual complex volume
representative does **not** have to be identified with the maintained kernel
to use the new Euler defect. That identification was stronger than this
argument needs. The following additional connections preserve the existing
datum and all earlier routes.

The strongest new algebraic route is in
[QuadraticCommutatorSelection.lean](../../Drk/Papers/NoFreeParameters/QuadraticCommutatorSelection.lean).
It uses an arbitrary calculated single tangent commutator, rather than
selecting the balanced diagonal example first:

\[
A=uv^\dagger-vu^\dagger,\qquad Q_{\mathrm{tan}}=A+\operatorname{tr}(A)I,
\qquad Q_{\mathrm{tan}}^2=cI,\quad c\ne0
\quad\Longrightarrow\quad \dim_{\mathbb C}T\le2.
\]

The new step is that the quadratic forces `A` nonsingular, without a
trace-zero or determinant-one premise. If `A` had a nonzero null vector,
putting `t=trace(A)` would give `c=t²`, `t≠0` and `A²=-2tA`. Then
`-A/(2t)` would be an idempotent of trace `-1/2`, contradicting the proved
trace/rank formula for finite-dimensional projections. Since the image of
the now-surjective `A` lies in `span{u,v}`, the dimension is at most two.
For candidates with `n≥2`, it is therefore exactly two. The algebraic
upper bound alone does not exclude `n=1`.

The two endpoints reuse the existing scalar conclusions either through the
same algebra representation or through the real-linear carrier map below.
They need no determinant-output formula, trace balance, horizontal covariance,
admitted time curve, complex-volume fixation, balanced diagonal choice or
new quadratic hypothesis. The actual identification with one tangent
commutator is still explicit. This removes those separate requirements from
this route; it does not prove that arbitrary Lie-algebra elements or sums of
commutators have a two-vector image.

- [IntrinsicReturnConnections.lean](../../Drk/Papers/NoFreeParameters/IntrinsicReturnConnections.lean)
  identifies the represented generated exponential with the calculated common
  Euler return at the frequency already obtained from `ScalarConclusions`.
  For the already balanced generator, the inherited quadratic proves `n=2`,
  and determinant one is then a conclusion. There is no determinant-output,
  admitted-curve or fixed-volume input on this branch. Its full represented
  generator identity is explicit and stronger than merely saying that a
  generator belongs to the relevant Lie algebra.
- [CarrierIntertwiningConnections.lean](../../Drk/Papers/NoFreeParameters/CarrierIntertwiningConnections.lean)
  replaces the abstract algebra representation by an injective real-linear
  map of the actual carrier that intertwines the same two operators. The
  existing quadratic passes through this map. No complex-linearity,
  surjectivity, finite-dimensional full RKHS or response-exhaustion input is
  used. The balanced endpoint computes its trace and commutator identities
  rather than requesting them separately.
- [HermitianVolumeConnections.lean](../../Drk/Papers/NoFreeParameters/HermitianVolumeConnections.lean)
  connects one actual exact kernel output to its evaluated Gram return:
  `Uᴴ G U = G` implies `conj(det U) det U = 1` when `det G ≠ 0`.
  The higher-dimensional common Euler quarter return violates even this
  modulus condition. One actual admitted event therefore gives `n=2`;
  one such computed future defect excludes initial admission by the existing
  recursive closure theorem. The fixed kernel evaluator, its nondegenerate
  Gram matrix and its evaluated action formula remain explicit construction
  data. No whole-state fixation or equality of K with an oriented volume is
  imposed.

The actual carrier identification is still a construction calculation. In
the general single-commutator route its precise equation is

\[
Q(jx)=j\bigl((uv^\dagger-vu^\dagger+
\operatorname{tr}(uv^\dagger-vu^\dagger)I)x\bigr)
\quad\text{for every carrier vector }x.
\]

Here `Q` is the existing return generator, and the injective real-linear map
`j` places the intrinsic carrier in that same response space. Its quadratic
coefficient is taken from the existing scalar conclusions. The new theorem
uses this equation; it does not
assert it for every DRK realization. An induced Lie-algebra action alone
does not transfer an associative quadratic identity. The actual intertwined
action does, as the new real-linear bridge proves.

The source audit found no existing supplier hidden under another variable
name: `ClosureProposal` records the nonzero kernel, carriage predicate and
actual partial action; its branch gives exact recursive output. It does not
construct a tangent representation or single commutator. `KernelCarriage`
propagates existing kernel readouts, and `KernelRealization` supplies the
same RKHS evaluation, but neither identifies that actual generator with the
intrinsic tangent commutator. The optional C1–C7 interface stores predicates,
not a definition of intrinsic operator generation. These facts describe the
current formal interfaces; they are not a counterexample to the intended
full datum or a proposed new DRK requirement.

Validation: the full `PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check`
passed with 3,104 build jobs, 40 check files and 583 axiom reports, including
21 new reports. Only the standard axioms `propext`, `Classical.choice` and
`Quot.sound` occurred. The exact ball-family and matrix regressions also
passed. Earlier proof sources remain unchanged. See the
[verification record](../../checks/return-connections-verification.json).

October 3 intrinsic determinant-line calculation, following the full audit:
[IntrinsicDeterminantLine.lean](../../Drk/Papers/NoFreeParameters/IntrinsicDeterminantLine.lean)
computes the induced action on the projective tangent
`Hom(L, V/L)` and its top alternating volume, in arbitrary finite complex
dimension. [DeterminantLineFlow.lean](../../Drk/Papers/NoFreeParameters/DeterminantLineFlow.lean)
computes the corresponding continuous return, derivative and trace.

Write the ambient stabilizer as `g = diag(A, λ)` on a carrier of complex
dimension `n+1`, with `det(A) λ = 1`. The tangent has dimension `n`.
Precomposition by the inverse line action and postcomposition by `A` give

\[
U=\lambda^{-1}A,\qquad
\chi=\det U=\lambda^{-(n+1)}=(\det A)^{n+1}.
\]

The factor `λ⁻¹` is calculated from the Hom action; it is not an independently
supplied return factor. Ambient determinant one also proves `λ ≠ 0`, so no
separate invertibility input is added. For a nonzero tangent volume `Ω`, its
return is `Ω′ = χ Ω`, and exact return is equivalent to `χ = 1`. The compact
tangent determinant has character `χ`; the noncompact cotangent determinant
has character `χ⁻¹`. Both individual exact-return conditions are equivalent.
Their paired character is one in every dimension.

For `A(t) = diag(exp(i t b_j))`, set `s = ∑ b_j` and
`λ(t) = exp(-i t s)`. The induced tangent and determinant returns are

\[
U(t)=\operatorname{diag}(e^{it(b_j+s)}),\qquad
\chi(t)=e^{it(n+1)s},\qquad
\operatorname{tr}Q=i(n+1)s.
\]

Thus `χ(t) = 1` for every real `t` if and only if `s = 0`. This is connected
to the existing determinant derivative in `TraceReturn`. It is a condition
on the complete continuous return, stronger than returning at one selected
time.

| Complex dimension | Ambient dimension | Compact determinant factor | Noncompact determinant factor |
| --- | --- | --- | --- |
| 1 | 2 | `exp(2 i t s)` | `exp(-2 i t s)` |
| 2 | 3 | `exp(3 i t s)` | `exp(-3 i t s)` |
| 3 | 4 | `exp(4 i t s)` | `exp(-4 i t s)` |
| 4 | 5 | `exp(5 i t s)` | `exp(-5 i t s)` |
| n | n+1 | `exp((n+1) i t s)` | `exp(-(n+1) i t s)` |

The weight `n+1` is relative to the ambient distinguished-line phase. If
instead the **tangent** is the central rotation `U(t) = exp(i r t) I_n`, its
determinant is `exp(i n r t)`. These are the same calculation with different
specified rates: take every `b_j = r/(n+1)`.

For every `n ≥ 2`, the rates `(1,-1,0,…,0)` give the nontrivial tangent flow
`diag(exp(i t),exp(-i t),1,…,1)` with exact individual determinant-line
return. For `n > 2` this example has stationary extra tangent directions and
does not satisfy the existing nonzero quadratic on the complete tangent;
it is not claimed to realize the full DRK datum. Independently, the diagonal
unit phases preserve every coordinate in the Hermitian pairing. Consequently
the fixed canonical scalar kernel readout is unchanged under simultaneous
action on both arguments even when `χ ≠ 1`;
the common character cancels with its conjugate. No scalar repair of the
kernel is performed in either calculation.

The common Euler return gives a different, dimension-sensitive result.
[DeterminantEulerReturn.lean](../../Drk/Papers/NoFreeParameters/DeterminantEulerReturn.lean)
calculates the balanced two-coordinate generator in dimension `n=m+2`:

\[
Q_n=\operatorname{diag}(i,-i,0,\ldots,0),\qquad
R_n(t)=\cos t\,I+\sin t\,Q_n,
\]
\[
\det(aI+bQ_n)=(a^2+b^2)a^{n-2},\qquad
\det R_n(t)=(\cos t)^{n-2}.
\]

The polynomial identity is proved for complex `a,b`, and the Euler
specialization uses real sine and cosine. Thus the tangent determinant-line
factors are `1`, `cos t` and `cos² t` in dimensions 2, 3 and 4. At `t=π/2`,
every higher-dimensional member sends a nonzero tangent determinant
representative to zero. It therefore cannot provide invertible transport
on the dual determinant line either. This is a genuine defect of this common
Euler return. Its extra diagonal entries are `cos t`;
the exponential `exp(t Q_n)` instead has extra entries `1` and determinant
one. The two returns coincide in dimension two. Applying the defect to
universal selection requires establishing that this same common Euler
construction, with the calculated single-commutator generator, is the actual
return constrained by the datum. A reduced matrix example alone does not
assert that identification.

An analytic corollary of the proved determinant formula explains the trace
issue: `χ′(0)=0` in every dimension, but `χ″(0)=2-n`. For `n>2` and
`0<|t|<π/2`, the determinant lies strictly between zero and one, so the
individual determinant representative fails exact return even locally,
before any singularity. Its inverse character also differs from one. The
defect begins at second order: `χ(t)=1-(n-2)t²/2+O(t⁴)`. For this common
Euler return `R″(0)=-I`; for the exponential `R″(0)=Q²`, which cancels the
second determinant variation. These derivative and local-inequality
corollaries are mathematical consequences of the formula, not additional
Lean theorem claims in this update.

**Selection consequence.** Exact nonzero determinant-volume return throughout
the calculated common Euler family selects `n=2` within that family. For
general stabilizer flows, exact individual determinant-line return gives
trace balance; that condition alone does not select `n=2`, and combining the
two dual determinant characters does not change that. The existing single-
commutator route remains stronger: the computed tangent generator
`Q = B + trace(B) I` has trace `(n+1) trace(B)`; trace balance makes `Q=B`,
whose image lies in `span{u,v}` for `B=uv†-vu†`. The same nonzero quadratic
makes it surjective and gives dimension two. The new geometric character
calculation does not by itself identify the maintained kernel with a fixed
determinant-line representative or identify the whole-state generator with
that single commutator. These identifications cannot be supplied by fixing
the entire successor state, which the datum does not require.

Validation: the full `make check` passed 3,100 build jobs, 36 check files and
562 axiom reports, including 42 new reports. Only the standard allowed axioms
occurred; all imported-source, publication and exact-arithmetic checks passed.
See the [intrinsic determinant verification record](../../checks/intrinsic-determinant-verification.json).
The earlier review PDFs remain the snapshots described by their own records.

October 3 full selection audit (after checkpoint `ff0cad6`): the new
[audit PDF](../../output/pdf/drk-full-selection-audit.pdf) records the
dependency review, logical statements and English readings. Earlier routes
and review PDFs remain intact. This audit does **not** assert unconditional
DRK selection.

- [ClosureConnections.lean](../../Drk/Papers/NoFreeParameters/ClosureConnections.lean)
  derives the transport cocycle without admission/regularity inputs, propagates
  a proved successor invariant, and obtains actual derivative and metric
  preservation from the same local action and Gram-return formula. Its joint
  wrapper supplies the formerly separate `hdiff` and `hmetric`. The canonical
  scalar-kernel constructors now get a nonzero evaluation from the datum.
- [DeterminantConnections.lean](../../Drk/Papers/NoFreeParameters/DeterminantConnections.lean)
  cancels the datum's nonzero kernel in the actual pair-valued output. A computed
  determinant multiplier gives determinant one and its recursive preservation;
  one computed future defect excludes initial admission. No state calculus or
  equality of input and successor states is required for this argument.
- [BoundaryConnections.lean](../../Drk/Papers/NoFreeParameters/BoundaryConnections.lean)
  supplies generator stability from a nontrivial stable two-term return,
  computes the canonical horizontal dimension, and connects the original and
  return-generated complex dimensions through their common real carrier.
  Primitive absorber identification is still explicit on the C7 route.
- [CommutatorSelection.lean](../../Drk/Papers/NoFreeParameters/CommutatorSelection.lean)
  computes, in arbitrary dimension, `A = uv† - vu†` and its tangent generator
  `Q = A + trace(A) I`. Trace balance gives `Q = A`. Its image is contained
  in `span{u,v}`; the existing nonzero quadratic makes it surjective. This
  proves dimension at most two without covariance or C7. It also identifies
  the previously calculated balanced CH² generator as one such commutator
  and transports the existing scalar quadratic through the same representation.
- [ReturnConstructionConnections.lean](../../Drk/Papers/NoFreeParameters/ReturnConstructionConnections.lean)
  defines the flow as the representation of the existing generated exponential.
  Its Euler formula, initial value, derivative and nonzero quadratic follow from
  the existing scalar conclusions. The combined dimension theorem needs no
  independently supplied flow, frequency, derivative, trace, quadratic or
  lower bound by two: trace balance also excludes dimension one. It retains
  the actual admitted parameter family, determinant-output identity and
  single-commutator identification for that same representation.

The necessary construction question is now precise: does the **same actual**
kernel/state evaluation have this represented generator and this determinant
multiplier? A determinant formula alone does not identify an entire matrix
action. The conjugate-paired multiplier instead fixes determinant modulus;
ambient determinant one is not automatically tangent determinant one. The
canonical central action `iI₂` and the balanced action `diag(i,-i)` have
different traces and determinant evolution, although both have half-return
`-I₂`. They must not be equated by renaming variables.

The diagnostic [dense 4×4 check](../../checks/DenseCouplingChecks.lean) proves
skewness, a nonzero Euler quadratic, trace zero, determinant-one flow and
nonzero entries in every off-diagonal position simultaneously. It is **not**
a full DRK countermodel. It proves that this reduced matrix conjunction alone
does not select dimension two. The
[spectral calculation](../../checks/SpectralMultiplicityChecks.lean) shows
why: trace balance gives equal positive/negative Euler multiplicities, not
rank one. The commutator route obtains an image bound by calculation instead
of inserting minimality or horizontal covariance.

Recursion can replace every-stage inputs only after proving their preservation
by the actual successor. Kernel-defined readouts are already preserved;
arbitrary supplied joint-response maps need a computed intertwining law.
An equivalent reformulation of C7 or cyclicity cannot supply its own premise.
Full geometric realization, candidate coverage and existence remain distinct
from these proved conditional dimension theorems.

Validation: the full `make check` passed all 33 check files and 520 axiom
reports (57 new), with standard axioms only; source and exact-arithmetic
checks passed. See the [audit verification record](../../output/pdf/full-selection-audit/verification.json).

The [active declaration role index](../../docs/lean-review-roles.md) labels
main results, bridges, support, alternative routes, diagnostics and open
targets. The labels describe their role, not whether their realization inputs
have been discharged. Matching comments appear in every indexed Lean declaration.

October 3 addition: [TraceReturn.lean](../../Drk/Papers/NoFreeParameters/TraceReturn.lean)
computes the determinant derivative of an arbitrary full matrix response:
`d(det U)/dt at 0 = trace Q` when `U(0)=I` and `U'(0)=Q`. No common horizontal
action, covariance, diagonal form, or C7 is used. For a specified block
decomposition, the trace is `trace A + trace D`, with unrestricted cross-block
couplings. Those couplings remain in the determinant and can affect higher
orders.

The existing `trace_zero_of_represented_flow` supplier now calls this general
derivative and no longer takes horizontal sign-flip or swap conditions. Its
dimension-selection caller is otherwise unchanged; that caller still uses
horizontal covariance in the separate dimension-dependent rate argument.

The module connects this derivative to the SAME actual kernel return along
admitted curves. Given a verified local formula
`kernelReturn P (γ t) = det(U t) • P.kernel`, exact reproduction and the datum's
nonzero kernel force `trace Q = 0`; nonzero trace gives actual kernel drift
arbitrarily close to the return. That return formula is a realization input,
not a newly asserted datum clause or a consequence proved from proper carriage.

The Hermitian formula `det(U t) * conj(det(U t)) • P.kernel` instead yields
`Re(trace Q) = 0`. This distinction matters for the existing determinant-kernel
source, whose transformation law pairs holomorphic and antiholomorphic
determinant factors (with a reciprocal on the negative branch). A common unit
phase cancels in that pairing. Identifying a phase-sensitive determinant
representative with the maintained return is still unresolved; neither trace
balance alone nor these bridges prove dimension two. The focused checks are in
[TraceReturnChecks.lean](../../checks/TraceReturnChecks.lean).

October 3 validation: the full `make check` passed (3,092 build jobs,
26 check files and 463 axiom reports), as did the separate supplier audit
(26 reports). Only the existing allowed axioms occurred. The original forward
and contrapositive proof sources were preserved, and all exact arithmetic and
imported-source checks passed. See the
[trace-return validation record](../../output/pdf/contrapositive-selection/trace-return-regression.json).

October 2 addition: [CH2BalancedReturn.lean](../../Drk/Papers/NoFreeParameters/CH2BalancedReturn.lean)
derives the balanced tangent generator `diag(i,-i)` from the existing
commutator difference `H1-H2`, then proves its quadratic, Euler exponential,
determinant-one flow and half/full returns. Its declarations have BRIDGE and
SUPPORT source labels; this addition is not yet included in the earlier review
PDF or generated declaration index. The [supplier audit](return-supplier-audit.md)
records its checked connection to the shorter route's matrix conditions and
the scope of the CH² candidate calculation.

Validation: `make check` passed all 25 check files (451 axiom reports), and the
separate supplier check passed 26 reports. The exact arithmetic checks also
passed. See the [balanced-return verification record](../../output/pdf/contrapositive-selection/balanced-return-regression.json).

September 23 source calculation: [kernel boundary factorization](kernel-boundary-factorization.md)
derives the negative kernel's endpoint response and explicit real return
coefficients in the source's centered C² geometric chart. It proves C7 for
that calculated candidate response without a containment premise. Identifying
this earlier geometric response/flow with the intrinsic whole-state evaluation
remains an obligation of that route. The new shared-return dimension theorem
above does not require that boundary-response identification. See FPL-T11 for
the earlier route's scope.

Entry module: `Drk.Papers.NoFreeParameters`. The C7/Euler implication to n=2
is now connected for the generated-boundary response. Full geometric existence
and classification coverage remain separate. The original dimension theorem
takes C7 explicitly. The connected recursive
proof now derives response exhaustion in the skew two-term model without
finite-dimensionality. The evaluated-image route constructs containment;
its intrinsic boundary/primitive-absorber identification remains explicit. The auxiliary tests
remain distinct from the full DRK predicate.

September 23 downstream connection: [C7 + Euler selection](c7-euler-selection.md)
derives the complex response line and n=2 from C7 for the return-generated
absorber and the geometric n−1 count. The existing C7 return proof is also
connected through its shared algebraic core; no new single-channel input is used.

| Claim | File / declarations | Actual scope |
| --- | --- | --- |
| Kernel, metric and measure through the same actual return | [KernelGeometryMeasure.lean](../../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean): `recursive_maintained_geometry`, `state_eq_of_section_eq`, `scale_eq_one_after_measure_transport` | Exact comparisons and predecessors preserve the existing kernel-determined whole-state metric and its fixed diagonal-weighted Hausdorff measure at every actual iterate. No independent isometry or measure-preservation input is used by the main theorem. The section/action formula, full metric readout and intended measure identification remain explicit. See [the logical steps and input audit](kernel-metric-measure.md). |
| FPL-T11: kernel-derived geometric factorization | [KernelBoundaryResponse.lean](../../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean): `kernel_hasDerivAt`, `horizontal_iff_responses_zero`, `centered_two_return_real_factorization`, `centered_two_response_c7` | Calculates the endpoint jet, horizontal subspace, geometric flow and explicit u,Qu coefficients at every nonzero radius in the centered C² chart. C¹ and C³ calculations expose the scope without declaring retained state content a kernel defect. No full DRK identification or universal selection conclusion. |
| Build on C7: complex response and n=2 | [C7Euler.lean](../../Drk/Papers/NoFreeParameters/C7Euler.lean): `generatedComplexEquiv`, `boundary_selection_of_return_c7`, `boundary_dimension_two_of_return_containment`, `recursive_boundary_dimension_two` | The established negative quadratic/Euler return constructs the complex action and generated absorber on a preserved boundary subspace. C7 gives one complex boundary dimension; the same geometric n−1 count gives n=2. A connector derives C7 via the original containment/inverse-identity proof. The boundary can be proper in the ambient RKHS. No complex-line rank or SingleChannel hypothesis is added. See [the argument and exact inputs](c7-euler-selection.md). |
| Primitive-absorber identification: conditional only | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `absorber_mismatch_has_independent_evaluations`, `identify_evaluated_absorber`, `single_channel_evaluation_iff_c7`; [ConjunctiveReturn.lean](../../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean): `recursive_primitive_absorber_identification` | Mismatch produces two independent actual evaluations. Supplying single-channel evaluation excludes them, but for a nonzero primitive line that premise is equivalent to C7 under the same return. The September 23 audit withdraws this route as an independent datum/C6 bridge; the conditional lemmas remain valid. |
| C7 connected to actual recursive reproduction | [ConjunctiveReturn.lean](../../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean): `recursive_scalar_conclusions_with_c7`, `recursive_evaluated_response_with_c7`, `recursive_evaluated_c7_and_renewed_response` | The joint scalar conclusions give zero defect, contradicting the skew two-term non-C7 defect witness without finite-dimensionality. The evaluated-image route constructs its absorber and containment from a generator-preserved boundary subspace. Both recursive events retain scalar conclusions and the complete renewed Σ′ response. Identification with the primitive geometric absorber remains open. See [the connection](c7-evaluation-connection.md). |
| Candidate application and its scope | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `higher_complex_dimension_kernel_defect`; [Exhaustion.lean](../../Drk/Papers/NoFreeParameters/Exhaustion.lean): `scalar_containment_iff_c7` | For every n≥3, a response of complex dimension n−1 mapped into its complex absorber line has a kernel-pair defect. Identifying that map with the intrinsic candidate return remains open. For nonzero scalar transport, containment is equivalent to C7, so the available phase map cannot discharge that premise under non-C7. See [the candidate application](c7-selection.md). |
| Non-C7 gives a kernel defect, conditional response model | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `kernel_defect_of_not_c7` | Directly proves ¬C7 → ∃z,w, Δ_T(z,w)≠0 when the same response T maps the admitted response into its finite-dimensional absorber. No exact-return premise or two-term formula is used. Channel containment is inherited from the existing conditional exhaustion theorem and remains unproved for the intrinsic DRK action. |
| Existential defect criterion | [ReturnInvariant.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean): `twoTerm_returns_iff_quadratic`, `exists_defect_iff_quadratic_failure`, `exists_defect_of_one_quadratic_failure`; `ConjunctiveReturn.no_kernel_defect_of_scalar_conclusions` | For b≠0 and skew Q, one kernel-pair defect exists iff the mixed-return quadratic identity fails. Failure on one vector suffices. The joint scalar conclusions make all these defects zero; deriving incompatibility with non-C7 from the intrinsic boundary construction remains open. See [the proof attempt](full-conjunction.md). |
| Full conjunction, scalar progress | [ConjunctiveReturn.lean](../../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean): `C7FromFullConjunction`, `scalar_consequences_of_joint_return`, `joint_recursive_consequences`, `normalization_at_every_return` | The full C7 target is recorded as open. The same analytic branch yields recursive pair/response closure, balance and scalar conclusions; the generated algebra's dimension two and Euler/positive return are derived, without channel containment. Actual flow/response formulas remain explicit inputs. See [the attempt and remaining obligations](full-conjunction.md). |
| Direct kernel defect | [ReturnInvariant.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean): `kernelDefect_eq_gram`, `returns_iff_defect_zero`, `not_returns_of_defect_ne_zero`, `nonzero_gram_has_defect`, `kernelDefect_twoTerm`, `kernelDefect_of_quadratic` | Pointwise returned-minus-maintained Gram kernel equals the Gram-operator defect paired with kernel sections. One nonzero value excludes return without C7. The quadratic family has scalar defect (a²+ω²b²−1)K. Candidate-specific action identification remains necessary; ordinary canonical composition factors are recorded separately in [kernel-defect-test.md](kernel-defect-test.md). |
| Mixed real–phase return invariant | [ReturnInvariant.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean): `quadratic_of_kernel_flow`, `negative_quadratic_of_return`, `ellipse_iff_return`, `eigenmode_invariant`, `det_returnMatrix` | Exact return in aI+bQ is equivalent to a²I−b²Q²=I. For b≠0 it derives quadratic closure; nonzero response gives a positive frequency and a²+ω²b²=1. The same invariant composes and constrains eigenfrequencies, without assuming rank or determining multiplicity. Identifying this family with the intrinsic DRK boundary action remains open. |
| Actual produced response and recursive admission | [ProducedResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/ProducedResponse.lean): `pair_hasDerivAt_iff`, `pair_responseSet_eq`, `produced_response_admitted`, `recursive_pair_response`, `recursive_pair_response_mem` | Every actual pair response is exactly (0,w), with w the full actual Σ′ response. Renewed admission retains it through the same recursive history. No chosen channel, rank, future detection or ambient-open admission. This is not a proof of the geometric boundary line claim. |
| Remaining-premise audit | `RecursiveJoint.recursive_detection_iff_cyclicity`; [ResponseGap.lean](../../Drk/Papers/NoFreeParameters/ResponseGap.lean): `actual_pair_response`, `actual_update_is_euler_half_return`, `extra_survives_with_nonzero_balance`, `not_joint_conclusions` | Future detection is equivalent to cyclicity under the other premises. The example's pair derivative is (0,-v): an extra state direction survives in Σ′ without changing K. It refutes whole-chart cyclicity from the analytic conditions, but that chart has not been identified with C7's boundary response. No C7 obstruction or full DRK model is established. |
| Calculated section-state recursion | [SectionRecursion.lean](../../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean): `recursive_domain_iff_fixed`, `transport_fixes_admitted_variation`, `future_detection_iff_initial`, `section_constraintSpace`, `section_return_constraintSpace` | For the explicitly idempotent source projection action, prior production fixes admitted states and admitted curve velocities. Idempotence is an additional hypothesis, not a consequence of exact K return. Repeated coupled tests equal their initial values. The ambient intersection is ker C ∩ ker(CP); the actual returned-kernel derivative gives the whole ambient space. Intrinsic admission/response identification and C5–C7 remain open. |
| Quadratic scalar classification | [QuadraticReturn.lean](../../Drk/Papers/NoFreeParameters/QuadraticReturn.lean): `complex_classification`, `coefficients_of_periodic_return` | A=ℝ[Q], real dimension two, and an actual positive exponential return produce A≃ℂ and e(Q)=iω with ω>0. The quadratic relation and its negative coefficient are derived. These return premises still need a full-datum derivation. |
| Euler and complete horizontal exhaustion | [QuadraticEuler.lean](../../Drk/Papers/NoFreeParameters/QuadraticEuler.lean): `joint_scalar_horizontal_restriction`, `return_flow_formula`, `half_return`, `normalized_half_return`, `least_positive_return`, `cyclicEquiv` | Proves J²=−1, both exact Euler half-returns and least period 2π/ω. C7's nonzero cyclic A-module becomes a complex line under the derived scalar action; no prior complex rank is assumed. Compatible real scalar multiplication is preserved. |
| Joint reproduction/metric results | [MetricReturn.lean](../../Drk/Papers/NoFreeParameters/MetricReturn.lean): `coefficients_of_metric_response`, `complex_classification_of_metric`, `cyclicity_of_actual_action`, `joint_consequences_of_branch` | Exact reproduction supplies stationarity/balance; nonzero phase contribution forces nonzero horizontal response. The quadratic scalar action preserving the real metric gives the complex algebra and positive period; actual channel increments plus metric preservation give complete horizontal cyclic exhaustion. Periodicity and cyclicity are outputs. Intrinsic quadratic generation, the common response realization, phase contribution and channel containment remain explicit. |
| Recursive joint response | [RecursiveResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean): `transport_cocycle`, `AdmittedVariation.iterate`, `recursive_balance`, `exhaustion_of_recursive_balance`; [RecursiveJoint.lean](../../Drk/Papers/NoFreeParameters/RecursiveJoint.lean): `joint_consequences_of_recursion` | Actual output-to-input feedback composes the derivative at successive states. The same admitted variation must satisfy horizontal/real-phase cancellation at every return, without ambient open admission. Future incompatibility excludes a present variation; detection of every off-channel direction gives exhaustion and connects to the scalar/Euler results. Computing those recursive constraints from the intrinsic construction remains open. |
| Joint C5–C7 target | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `Requirements.NecessityTarget`, `necessity_iff_each`, `from_datum`, `failure_excludes_datum` | Full datum and C1–C4 are jointly available. Defines the open target and proves logical bookkeeping; does not assert a proof of that target. |
| Stationary return in the joint argument | [ReturnBalance.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean): `return_hasFDerivAt_zero_of_branch`, `return_hasGradientAt_zero`, `branch_balance`, `exact_return_of_stationary`, `branch_of_stationary_return` | Exact local return gives zero derivative and cancellation through a verified joint response formula. Stationarity throughout a connected open chart plus an exact anchor gives exact return; renewed output admission supplies a structural branch. Intrinsic response identification and C5–C7 necessity remain open. |
| Whole-state response / optional channel criterion | [WholeStateResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean): `response`, `response_space_finrank`, `exhaustion_of_actual_action`, `response_identity_of_open_admission` | The derivative is computed from the actual partial action. Metric preservation retains admitted dimension; local state increments in a finite channel are an optional sufficient hypothesis for exhaustion, not a DRK requirement. Predecessor admission for an idempotent action fixes states and retains all open-chart tangents. |
| C5 phase component | [PhaseResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean): `generated_kernel_supplies_phase`, `phaseLine_equivariant` | Nonzero positive complex K supplies an actual nonzero section-phase derivative and a real line. Boundary/action identification and field selection remain open. |
| Exact K and maintained norm | [KernelTransport.lean](../../Drk/Papers/DistinguishedReproducingKernel/KernelTransport.lean): `adjoint_comp_eq_id`, `inner_preserved`, `norm_preserved` | Continuous complex-linear transport returning the Gram kernel preserves the full H_K norm, using density of sections. No separate isometry is supplied. |
| C7 via response preservation | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `exhaustion_of_kernel_return`, `exhaustion_of_finite_metric_channel`, `dimension_two_of_metric_preserving_channel` | Exhaustion follows when the same norm-preserving response lands in a finite-dimensional admitted channel, without a fixation premise. Channel/action identification remains explicit; the dimension corollary retains the complex-line and CR-count inputs. |
| FPL-001 / C4 | [Analytic.lean](../../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean): common-limit/admission results, `generated_kernel_integral` | Admission forces stable presentations of the same action; a supplied isometric L² realization of H_K gives an integrable kernel pairing returning K. Does not supply the measure or whole-state integral. |
| FPL-001 / C4 follow-up | [KernelRepresentation.lean](../../Drk/Papers/DistinguishedReproducingKernel/KernelRepresentation.lean): `generated_counting_representation`, `basis_independent` | Positive K constructs an integrable representation on Hilbert-basis indices without a supplied L² isometry or measure density. Identifying it with the whole-state action remains open. |
| FPL-002 / C5–C6 | [ScalarResponse.lean](../../Drk/Papers/NoFreeParameters/ScalarResponse.lean): `absorber_rank_one`, `absorber_eq_kernel_orthogonal`, `unique_correction`, `normal_fixed`, `absorber_preserved`, `remainder_in_kernel` | Real Hilbert response space plus nonzero continuous scalar defect yields a canonical real line. Its metric, boundary first-variation interpretation and use by the DRK action remain open. No C7 or rank-one input. |
| Optional scalar route / C7 | Same file: `exhaustion_of_metric_preserving_correction` | If the canonical correction preserves the entire admitted response norm and the absorber is admitted, exhaustion follows. Identification with the full action remains open. |
| FPL-005 / FPL-006 | [Exhaustion.lean](../../Drk/Papers/NoFreeParameters/Exhaustion.lean): `ResponseData.C7`, `response_dimension_one`, `dimension_two`, `dimension_one_excluded`, `higher_dimensions_excluded`, `complexLineModel_satisfies` | Explicit response exhaustion plus a separately supplied complex-line rank and response-degree count. Proves n=2 and excludes n=1 / n≥3 within that model. The example is response-only, not a DRK branch. |
| FPL-T01 | [BoundaryTest.lean](../../Drk/Papers/NoFreeParameters/BoundaryTest.lean): `central_iff_horizontal_zero`, `omega_unitary_invariant`, `bracket_unitary_equivariant`, `vertical_axis_fixed`, `center_preserved_by_bracket_equiv` | Any complex inner product space; explicit Heisenberg bracket. Center is exactly the real axis. |
| FPL-T02 | Same file: `phase_square`, `invariant_real_linear_readout_zero`, `horizontal_complex_dimension`, `ch3_center_test` | No horizontal dimension is selected; linear readout obstruction assumes invariance under −I only. |
| FPL-T03 | [BallNormalization.lean](../../Drk/Papers/NoFreeParameters/BallNormalization.lean): `normalized_radial_mass` | Genuine interval integral, all positive dimensions represented as n+1. |
| FPL-T04 | Same file: `cutoffPrimitive_hasDerivAt`, `raw_radial_cutoff`, `raw_radial_cutoff_tendsto_atTop` | Exact integral and divergent cutoff limit. Does not formalize polar-coordinate change or rule out alternate state norms. |
| FPL-T05 | [Exact arithmetic script](../../scripts/check_ball_family.py) | Finite moment and metric-determinant checks; not a replacement for the full analytic theorem. |

Namespaces: `Drk.FPL.BoundaryTest`, `Drk.FPL.BallNormalization`, and
`Drk.FPL.Exhaustion`, and `Drk.FPL.ScalarResponse`; the analytic bridge is in
`Drk.DRK.Analytic`.
`make check` compiles both the original structural foundation and these new
tests, checks examples and axiom dependencies, and reruns all exact arithmetic.

The mathematical dependency is pinned to mathlib v4.29.1. No historical
`Drk` module or algebraic application bridge is imported. Standard mathlib
axioms (`propext`, `Classical.choice`, `Quot.sound`) are distinguished from
unproved project premises; no custom axiom or `sorryAx` is allowed by the check.

See the [C4–C6 derivation report](c4-c6-derivation.md) for the precise open
construction targets and the [joint C5–C7 report](joint-response-requirements.md)
for the new conditional exhaustion routes. Still to construct: the same
kernel-generated whole-state action, admitted domain, and actual response
linking C1–C7. The original dimension theorem assumes C7; the response-transport
routes derive it under explicit hypotheses. The [quadratic-return route](quadratic-return.md)
now obtains the complex horizontal line from complete cyclic exhaustion by
the generated scalar algebra, while keeping the real vertical line distinct.
Derive and identify that return algebra/action and the geometric response
count, then establish full realization and classification coverage.
See [c7-selection.md](c7-selection.md).

The [joint metric follow-up](joint-datum-results.md) removes positive periodicity
and cyclic exhaustion from the premises of its stronger route. It does not yet
derive intrinsic quadratic generation or channel containment from the datum.
