# FPL Lean map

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

The remaining **open** construction calculation concerns the actual finite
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
hypotheses. The construction calculation still needed is to show that these
coupled tests force the scalar pair structure. Unfolding alone does not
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

**Remaining coverage:** `IntrinsicGeneratorRecovery.twoTerm_iff_recovered_pairBlock`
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
this geometric response/flow with the intrinsic whole-state evaluation, and
proving it must have this dimension, remain open. See FPL-T11.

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
