# C7 connected through the evaluated return

September 22, 2026. Follow-up to the Lean review and the author's request to
connect C7 without requiring the angular response to vanish.

**September 23 correction:** the later single-channel identification attempt
is withdrawn as a derivation from the datum. Its conditional theorem is valid,
but its added premise has the strength of C7 when the absorber is a nonzero
line. The original conditional kernel-defect contradiction remains valid.

**Subsequent September 23 development:** the author's instruction to build on
C7 is now implemented in [C7 + Euler selection](c7-euler-selection.md).
That route uses the established return algebra to construct the complex
response, applies C7 to its generated absorber, and obtains n=2 from the
existing n−1 count. It also reuses the original C7 proof through a shared
inverse-identity lemma. The withdrawn single-channel attempt below is not
a prerequisite for this downstream argument.

## The existing contradiction now uses the stronger return algebra

For the same combined return `T = a I + b Q`, the established scalar result
supplies `Q* = −Q` and exact kernel reproduction. Consequently

\[
T^*=2aI-T,\qquad T^*T=I,\qquad v=2a\,Tv-T(Tv).
\]

Let A be the admitted boundary response and B its identified absorber, with
B contained in A. If evaluation sends A into B, then both Tv and T(Tv) lie
in B. The identity therefore puts every v in A into B. Thus A=B.
Equivalently, non-C7 forces a nonzero kernel-pair defect, contradicting the
zero defect already obtained from the joint return.

`recursive_scalar_conclusions_with_c7` now calls
`kernel_defect_of_not_c7_twoTerm` with the skewness component of the existing
`ScalarConclusions`. **Its former `hfinite` input has been removed.** The
generic arbitrary-transport theorems still retain their own finite-dimensional
hypothesis; the two-term proof no longer depends on them.

This argument permits a nonzero Q and a nonzero angular/phase response. It
does not use angular vanishing, detection of every extra state direction,
or confinement of the complete Σ′ response to a line.

## Constructing the evaluated absorber

`ResponseData.evaluated A T hstable` constructs

\[
\text{admitted}=A,\qquad \text{absorber}=T(A).
\]

Its input `hstable` states forward preservation, T(A)⊆A. Equality with A is
not in the definition. For example, zero evaluation preserves A but fails
this equality for any nonzero A; the regression checks include that case.

For the two-term return, `twoTerm_preserves` derives forward preservation
from Q(A)⊆A. `evaluated_mem` proves containment in the constructed image,
removing an independently supplied channel-containment input on this route.
`evaluated_response_c7` then proves A=T(A) by the existing kernel-defect
contradiction, without a finite-dimensional instance.

## Recursive connection

`recursive_evaluated_response_with_c7` consumes the scalar results already
proved along the actual orbit. At each produced state Σₙ it constructs the
evaluated image of that state's boundary response and proves exhaustion.
The same Q, a and b occur in the scalar invariant, kernel defect and image.

`recursive_evaluated_c7_and_renewed_response` combines that result with the
actual pair-output and response theorems. It returns the current scalar
conclusions and exhaustion, the full response `(0,w)` with renewed admission,
and the next state's scalar conclusions and exhaustion. The generator
preservation hypothesis is confined to states on this history. It is not
inferred circularly from a preceding C7 conclusion.

## Why the added single-channel premise does not close identification

Write A for the admitted boundary response, L⊆A for the primitive absorber,
and B=T(A). The established exact skew return gives B=A. If L is nonzero,
B≠L produces two independent evaluated responses with actual admitted
preimages. This is the valid theorem
`absorber_mismatch_has_independent_evaluations`.

The next step previously assumed `SingleChannel B`, meaning that B contains
no independent pair. That assumption rules out the pair, but has not been
obtained from the datum. C6's statement about the primitive absorber L does
not by itself extend to the entire image B.

The new premise audit makes the strength precise. For nonzero single-channel
L⊆B, `singleChannel_iff_eq` proves

\[
\operatorname{SingleChannel}(B)\quad\Longleftrightarrow\quad B=L.
\]

`single_channel_evaluation_iff_c7` combines this with B=A and proves

\[
\operatorname{SingleChannel}(T(A))\quad\Longleftrightarrow\quad C7.
\]

Consequently the earlier conditional `identify_evaluated_absorber` and its
recursive wrapper remain useful algebraic implications, but are **not an
independent bridge from the datum**. The absence of the spelling `C7` in a
hypothesis does not make that hypothesis weaker. Recursion repeats the same
conditional implication; it does not discharge the premise.

The mismatch supplies an independent pair. The available proofs do not turn
that pair alone into a kernel defect: the existing two-coordinate phase
test preserves the kernel while retaining two independent responses. That
test concerns the response interface only, not full DRK. A proof for the full
datum must calculate the intrinsic boundary construction and its relation to
the absorber. No angular-zero or whole-state line restriction is introduced.

## What is proved, and what still needs realization

There are two established conditional routes and one audited alternative:

| Response model | Inputs beyond the existing scalar result | Proved result |
| --- | --- | --- |
| Previously specified absorber B⊆A | The same T sends A into B. | C7: A=B at each event; no finiteness. |
| Absorber constructed as T(A) | An admitted boundary subspace A preserved by Q. | Containment is constructed; C7: A=T(A), recursively with the complete produced response. |
| Specified primitive absorber L⊆A | Nonzero L and `SingleChannel T(A)`, with the same generator-preserved A. | Valid conditional identification; for a primitive line, the extra input is equivalent to C7. Withdrawn as a datum bridge. |

The second construction supplies a concrete meaning for an absorber generated
by evaluation. It does **not** prove that this image is the manuscript's
primitive scalar absorber or its generated horizontal line. No line or rank
claim has been inserted into the construction.

The attempted premise removal therefore has not closed primitive
identification. The present `ClosureProposal` does not compute those boundary
objects; `Requirements.c3` and `c6` are uninterpreted predicates. Reviewing
the frozen DRK source confirms that its analytic representation requires a
realization identifying its sections and comparisons with the maintained
kernel. Naming the arbitrary response subspaces does not supply that
construction. This is a limitation of the current formal connection, not a
proof that the full datum cannot imply C7.

## Would a complete C7 theorem make C5 and C6 redundant?

Yes, if that theorem constructs the **nonzero canonical first-order line**
from the same kernel-generated evaluation and proves that it exhausts the
boundary response. C5 and C6 could then be retained as consequences of the
construction, without being separate selection assumptions. They need not be
independent clauses. A proof that uses them as intermediate results is also
legitimate if they are already derived from the datum.

The present Lean `ResponseData.C7` states only A=L. This equality allows both
the zero subspace and higher-dimensional equal subspaces. The regression
checks demonstrate both cases; neither is asserted to be a DRK realization.
Thus bare equality does not establish nonzero first-order absorption or
canonical generation. Those properties must be proved somewhere, possibly
within the stronger C7 theorem. The existing dimension theorem specifically
uses a **complex** line and the geometric response count n−1; identifying a
real absorber line alone does not supply that complex-line statement.

See the [frozen companion clauses](tex/no-free-parameters-hybrid.tex) and
[DRK construction requirements](../distinguished-reproducing-kernel/tex/main.tex).

## Euler return and the identity endpoint

The established return calculation already derives a complex structure from
the same nontrivial two-term return and nonzero balanced response:

\[
Q^2=-\omega^2I,\quad \omega>0,\qquad
J=\omega^{-1}Q,\quad J^2=-I,
\]
\[
e^{tQ}=\cos(\omega t)I+\sin(\omega t)J.
\]

`normalized_mul`, `scalarMap`, and `exponential_formula` formalize these
steps; `scalar_consequences_of_joint_return` derives the negative quadratic
relation rather than assuming it. This calculation does not require the
withdrawn single-channel premise. It concerns the established two-term
realization, not a classification of every possible closure operator.

If the boundary response is exhausted by the orbit of one nonzero vector
under this generated scalar algebra, `cyclic_complex_dimension` gives one
complex dimension without separately assuming it. The remaining geometric
connection is precisely whether the paper's C7 identifies that complete
boundary response with this generated orbit. An arbitrary equality A=L does
not by itself provide that identification.

A full Euler cycle has endpoint I. Identity on the section space therefore
cannot by itself diagnose a failed return. The actual pair-valued action must
still preserve K, produce a state properly carrying K, and renew admission.
A collapse of the whole state to K fails proper carriage. Likewise, an
unabsorbed output cK with c≠1 fails exact kernel return. Neither failure
follows merely from an identity endpoint after a nontrivial cycle. The
nonzero coupled response remains part of the argument; a stipulated identity
map has not been offered as a full DRK realization.

Code: [Exhaustion](../../Drk/Papers/NoFreeParameters/Exhaustion.lean),
[JointResponse](../../Drk/Papers/NoFreeParameters/JointResponse.lean),
[ConjunctiveReturn](../../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean).

Checks: arbitrary-dimensional invariant subspaces with nontrivial phase
transport; failure of C7 for zero evaluation; the prior joint scalar output
feeding the new recursive connector; continued admission of the full produced
response. Verification results are recorded in
[the verification log](../../docs/verification.md).

The September 22 `PYTHONUNBUFFERED=1 make check` passed: 2,919 build jobs, 16 check files,
274 theorem dependency reports, all source-integrity checks and all existing
exact candidate/matrix checks. The new and connected proofs use only the
standard Lean/mathlib axioms; no custom axiom or proof placeholder was added.
The identification regressions include the real-field argument, the existing
joint scalar result feeding the recursive identification theorem, and a
two-response image that preserves its kernel while failing `SingleChannel`.
The latter tests the explicit input's necessity for this implication; it is
not a full DRK counterexample.

September 23 verification: `PYTHONUNBUFFERED=1 make check` passed again:
2,919 build jobs, 16 check files and **276 theorem dependency reports**.
The two new equivalence theorems use only standard Lean/mathlib axioms.
The equality-only C7 checks include a zero response and an equal pair of
two-dimensional subspaces. All source-integrity and exact candidate/matrix
checks passed; all 124 local links in the seven updated status documents
resolve. The parent project and frozen manuscripts were not edited.
