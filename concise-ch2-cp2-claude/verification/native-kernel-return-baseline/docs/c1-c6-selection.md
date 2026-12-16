# From the DRK datum to FPL selection

**September 22: direct selection without requiring C7 is active again.**
Investigate the [return invariant](../papers/no-free-parameters/return-invariant.md)
with the other datum-derived constraints to exclude incompatible candidates.
Exhaustion and counting response copies are not prerequisites for that route.
The [exhaustion-based theorem](../papers/no-free-parameters/c7-selection.md)
continues to state C7 explicitly where its dimension argument uses it.

Author direction, September 18, 2026: **start from the DRK datum**. C1–C6
record proposed necessary consequences of realizing that datum, not six
independent postulates imposed on a previously chosen geometry. Taken
together, those requirements are expected to leave only CH². C7 may be a
composite consequence, but is not a required premise. This is the theorem
to investigate, not a certified result.

The frozen published source remains unchanged.

## Proof direction

Write D(R) for faithful realization of the complete DRK datum by R, including
co-determination of its kernel, whole states, admitted domain and action.
The intended argument is:

\[
 D(R)\;\Longrightarrow\;\bigwedge_{i=1}^{6} C_i(R)
 \;\Longrightarrow\;\operatorname{Geometry}(R)\cong\mathbb C H^2.
\]

The arrows are proof obligations. The first derives the requirements from
the datum; the second uses their combined force. The author's “union of
requirements” means imposing all of them on the same realization. Requirements
may overlap, depend on each other, or express the same datum in different
ways. For example, exact first-component return in C2 is already present in
C1's pair equality. Independence of the six clauses is not required.

The geometry, measure and absorber cannot be chosen independently to make
individual clauses pass. Likewise, the current freely supplied Lean
`ClosureProposal` is a structural interface, not a formalization of all of
D(R). Its toy models cannot establish that the complete datum permits them.

Selection by necessary conditions does not require constructing a failing
closure operator on every excluded geometry. Once datum-derived requirements
are precise, their incompatibility can exclude a candidate directly. What
must be justified is the coverage of the candidates and the simultaneous
meaning of the requirements. To establish that exactly one realization class
remains, also show that CH² realizes the datum, with the intended equivalence
and normalization. This existence obligation is distinct from the implication
that every realization must have CH² geometry.

## Derivation ledger

| Requirement | Proposed source in the datum | Next proof obligation |
| --- | --- | --- |
| C1 | Whole-state pair-valued closure and continuing admission | Separate the direct unpacking from FPL's strict input-to-output growth; reconcile that growth with the latest DRK wording. |
| C2 | The maintained K is the first component of that same pair | Already checked structurally; connect to the realized action and its fixed identifications. |
| C3 | Kernel, action and admitted domain have standing through the same construction | Formalize that relationship faithfully; an arbitrary map bearing a K subscript does not supply it. |
| C4 | A realized kernel-generated action must be well-defined on its admitted whole state | Derive the applicable analytic/integral realization requirements; do not stipulate an independent norm merely because it reproduces K. |
| C5 | Non-kernel produced-state content must be accommodated while K is preserved | Establish the steps from the datum to a boundary response and a nonempty first-order absorber. Proper carriage alone is not yet that derivation. |
| C6 | The same construction must generate its absorption without external choices | Derive canonicity and the single-channel restriction jointly with C3–C5; do not replace these with the existence of a geometric center. |

The immediate work is this derivation ledger and the compatibility of its
consequences. The earlier candidate calculations are auxiliary material to
use only where that derivation warrants their representation choices.

## Status of the earlier candidate tests

Author clarification: **CH³ will not give non-projective reproduction.**
Derive its exclusion through the datum's combined requirements. It is not
a new premise, and an explicit CH³ integral is not a prerequisite for an
exclusion by incompatible necessary requirements.

More specifically, the author identifies the proposed failure as a Bergman
closure output `(c₃ K₃, Σ′)` with `c₃ ≠ 1`. For nonzero K₃, this contradicts
the exact first component of the DRK datum directly. C2 names that consequence;
it is not an additional axiom, and C7 is not needed for this exclusion.
The outstanding step is to derive the factor using the datum's own action,
measure, identifications and permitted absorption. It is not legitimate to
change those independently to make the factor one.

A reference-only check of the older FPL Lean development located
`IntrinsicRadialDivergence` in
[IntrinsicRadial.lean](../../Drk/Papers/NoFreeParameters/IntrinsicRadial.lean).
That path belongs to the parent FPL project, not the v2 build. Its
`residualClosure_eq` field assumes the closure output is
`(1 + boundaryResidue) K`; subsequent theorems correctly propagate that
assumption to an obstruction. They do not compute a CH³-specific coefficient.
No such coefficient has yet been located in the selected DRK/FPL sources.

The [first concrete test](../papers/no-free-parameters/joint-test.md) compares
the same ball-kernel recipe in dimensions 1–5. **Its normalized Trial B fails
DRK as constructed:** the domain and pairing were supplied independently,
contrary to joint generation. This is a violation, not merely missing evidence
of compliance. Its ordinary reproduction identity cannot establish C2 for
a realized DRK action. No CH³ whole-state output or residue has been computed.
The boundary-center calculation and the separate raw-volume divergence result
also give no non-projective DRK verdict. None is evidence against the proposed
joint C1–C6 selection.

The failure classification applies to this supplied trial in every dimension;
it does not by itself select or exclude a geometry. Its basis is the audit of
how the trial was constructed, not the scalar moment checks or a Lean
formalization of intrinsic generation.

## The transformation determinant condition

The [complete matrix examples](../papers/no-free-parameters/matrix-examples.md)
now cover CH¹, CH² and CH³, including explicit matrices, ball maps, complex
rotations and exact arithmetic checks. Their induced kernel covariance is
exact in all three dimensions; no constant CH³-only residue appears in this
geometric transformation calculation.

The author identifies `det = 1` as a condition on the transformation matrix
for the proposed CH² realization. Its link to the DRK closure action must be
specified. The following audit concerns the usual homogeneous isometry matrix;
it does not identify that geometric matrix with the whole-state closure action.

For the standard Hermitian form J of signature (n,1), a matrix satisfying
`M* J M = J` and `det M = 1` lies in SU(n,1). Such transformations exist for
both CH² and CH³. The general homogeneous/projective model is described in
[Cao–Gongopadhyay, §2.1](https://arxiv.org/pdf/1002.2479).

The homogeneous matrix determinant and the affine Jacobian determinant differ.
For the induced fractional transformation F, the ordinary Bergman coefficient
kernel has covariance

\[
 K_n(z,w)=j_F(z)\overline{j_F(w)}K_n(Fz,Fw),\qquad
 j_F(z)=\det_{\mathbb C}DF(z).
\]

In block coordinates, `j_F(z) = det M/(c*z+d)^(n+1)`. Setting `det M = 1`
does not remove the denominator. The existing FPL determinant-representation
calculation likewise uses the affine Jacobian, not just the homogeneous matrix
determinant; see the parent project's
[determinant covariance equation](../../papers/no-free-parameters/tex/compact-dual-kernel.tex).

An exact rational check takes the identity matrix and replaces its first/last
coordinate block by `[[5/4,3/4],[3/4,5/4]]`. In dimensions n=2 and n=3 it
preserves J and has determinant one. Yet `F(0)=(3/5,0,…)`, so the coefficient
kernel with `K_n(0,0)=1` has
`K_n(F(0),F(0))=(25/16)^(n+1)`. Its Jacobian is
`j_F(0)=(4/5)^(n+1)`, which supplies exactly the covariance factor.
This is a geometric calculation, not a DRK counterexample or an external
normalization proposed as a DRK repair.

Thus the outstanding implication is from the specified transformation and its
datum-generated action to exact kernel return and produced-state admission.
A formula relating the closure coefficient to `det M` would address the first
part, but has not been established by determinant-one symmetry alone. No CH²
existence theorem has been added to Lean on that basis.

## Published requirements

| Clause | Published content (§4) | v2 treatment |
| --- | --- | --- |
| C1 | Pair-valued closure; K ⊊ Σ ⊊ Σ′; output in operator domain | Formalize; reconcile strict state growth with current DRK. |
| C2 | Exact kernel return, not unabsorbed cK | Structural exactness started in DRK; scalar case pending. |
| C3 | Transform generated intrinsically by K | Requires a concrete mathematical generation criterion. |
| C4 | Integral well-posedness | Requires a specified integral, domain, normalization and convergence proof. |
| C5 | Nonempty first-order absorber line L_R inside V∂ | Keep the line and ambient response distinct. |
| C6 | Canonical single channel, with no external projection/counterterm | Define canonicity and generation on the same datum as C3–C5. |
| C7 | Entire first response exhausted: E∂ = L_R | Excluded from required premises; possible derived consequence. |

The conjunction concerns the same kernel, operator, state, domain and response.
Evidence that a candidate meets individual clauses under different choices
does not establish that it meets them jointly. Conversely, no failure of joint
selection follows merely because C7 is absent from the list of assumptions.

## Where the published proof uses C7

- §3, **Primitive Absorber Line**, argues from a single produced state to a
  first-order line. **No External Multiplicity** rejects independent response
  channels. These arguments precede the named predicate and must be audited for
  an implicit exhaustion assumption.
- §5, **Field Selection**, uses the floor/ceiling and rank-one boundary
  classification. This is distinct from the later dimension-two step and is
  itself conditional on establishing that classification applies.
- §7, **Boundary Response Exhaustion**, asserts E∂ = L_R. **Dimension Two** then
  combines this with the complex response-degree count n−1 to conclude n=2.
- The §4 candidate table and appendix **Higher and Lower Complex Hyperbolic
  Branches** use exhaustion to reject higher-dimensional complex candidates.

One whole output state may carry several jointly generated components; the
number of output states alone does not prove the dimension of its response.
That observation identifies a proof obligation in the current argument, not
a counterexample to the full C1–C6 conjunction. Also clarify the identification
between the vertical absorber L_R ⊂ V∂ and the CR-horizontal E∂ before comparing
their real or complex dimensions.

## Replacement proof obligations

1. Formalize the complete DRK datum and derive its necessary requirements.
   Keep intrinsic generation, integral realization, response and canonicity
   tied to that datum. Do not silently replace it with the weaker interface.
2. Combine the derived requirements to constrain the realization class and
   justify the coverage of any classification used. Do not independently
   select a candidate class that already assumes the desired conclusion.
3. Identify the incompatibilities excluding CH¹, CHⁿ with n>2, other fields,
   compact branches and products where these occur in that classification.
   Derive the exclusion from the joint requirements; do not assume C7.
4. Prove that CH² actually realizes the datum, including the requirements
   extracted from it, under the intended normalization.
5. State precisely whether uniqueness identifies the geometry or the whole
   normalized realization, and prove it up to the corresponding equivalence.
   If C7 follows, record its derivation; otherwise leave it out.

No C1–C6 selection theorem, its negation, or C7 has been added as a Lean axiom.
