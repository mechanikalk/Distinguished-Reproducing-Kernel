# Earlier Proofs and Their Formal Integration

The retained diagonal endpoint concerns the same vector `v = R(rootVector r)`, native inner
product, and native response `C` used by
`riemannHypothesis_of_arithmetic_closure`. It does not add a full Gram,
global intertwiner, width bound, or self-adjoint-domain requirement to that
endpoint.

## September 11: Import Identification Without Changing The Route

`RootPacket.lean` now imports `AlgebraicClosure.lean` directly. The
companion source files are unchanged. The new `zeta_zero_has_kernel_response`
uses these already proved results together, for every nontrivial zeta zero:

1. `SpectralCompatibility.arithmetic_coverage`: membership in the complete
   arithmetic strip-root set, with no line or width restriction.
2. `AlgebraicClosure.arithmeticKernelReadout_normalized` and
   `arithmeticKernelReadout_ne_zero`: a coefficient-one, nonzero formal
   kernel response for that root.
3. `AlgebraicClosure.arithmeticKernelReadout_intertwines`: the actual
   differential response equals the retained arithmetic Casimir action.

`kernel_readout_intertwines` uses the companion's exact identity with the
arithmetic operator already present here; the definitions are definitionally
equal. This makes the imported identification usable in the existing proof
without replacing its operator or response parameter.

The exact signed-kernel moments and reconstruction are proved in
`ExactKernelReproduction.lean`. Those identities reproduce kernel sections.
They do not state that the arithmetic packet action preserves a root response.
Likewise `finite_packet_diagonal_real` concerns a Hermitian matrix action on
Euclidean space, whereas `kernelResponseCasimir` acts on formal power series;
their identification on an admitted root is not a theorem in these files.

The companion therefore discharges the formal readout and differential-action
construction. Its response is a formal power series, whereas the original
resolvent root is a vector in the native Hilbert operator domain. These results
are not a proof that those two realizations coincide. No norm, domain admission,
or native Hermitian response is supplied by changing the codomain silently.

The original `NativeResolventRoot.lean` and existing RH endpoints are retained
unchanged. `ArithmeticKernelReturn.lean` and its different scalar-return
endpoint are not imported by this integration. No new endpoint, broader
transport requirement, or Gram identity is introduced.

## Retained Original Arithmetic Construction

The original Gaussian-theta paper is preserved at
`../pdf/The_Riemann_Hypothesis-2.pdf` (April 22, 2026). Proposition 8.1 and
Theorem 8.2 identify the replicated completion with the ordinary Gaussian
completed zeta and identify their complete nontrivial zero sets. Theorem 7.6
and Corollary 7.7 formulate admission at the scalar-object level, inherited
by all its zeros. Remark 7.9 explicitly says this version does not construct
an arithmetic evolution operator. Its scalar admission claim must not be
silently turned into a theorem about a particular Hilbert-space readout.

The compact-dual monograph has a direct native-operator construction in
`../../compact-dual-monograph-near-final/tex/chapters/ch5_spectral_realization.tex`,
Definition "Canonical compact-dual kernel realization". Its characteristic
resolvent pencil is `I-(s(1-s)-lambda0)R_K(lambda0)`. Given the stated
determinant identification and Fredholm setting, a zero supplies a nonzero
vector in this pencil's kernel, hence in `Dom(T_K)`, with
`T_K u=rho(1-rho)u`. Chapter 6's "Kernel determinant identification" is the
source claim supporting this route. Its finite coefficient identities and
nuclear/operator limit must be checked in their actual definitions, not
substituted by the behavior of a different scalar response.

The later `main-arithmetic-root-representation.tex`, sections "The retained
arithmetic identification" and "One complete arithmetic root representation",
explicitly retains the scalar function and constructs its full normal root
model, root eigenvectors, multiplicities, determinant identity, and common
scale group. No new arithmetic root enumeration or scalar identification is
needed. Its reference norm is distinguished there from the native compact
response norm.

Consequently "the arithmetic root construction is unfinished" is too broad
a description of the current formalization status. The unfinished task is
verification/implementation of the original native realization and the
required diagonal properties on those same arithmetic vectors. The new
boundary-function test below is not a replacement for that construction.

## Formalized Original Resolvent Step

`lean/NativeResolventRoot.lean` now follows Chapter 5's characteristic pencil
directly. It does not import `KernelTransport.lean` or
`KernelRootConstruction.lean`.

- `pencil_has_kernel` applies Mathlib's Fredholm alternative to
  `(lambda-lambda0)R0`; a singular pencil gives a nonzero kernel vector.
- `resolvent_root` uses the resolvent's actual domain-valued map and
  right-inverse identity to obtain `v=R0 u != 0` in the operator domain,
  with `T v=lambda v`. No boundedness of `T` is assumed.
- `resolvent_root_diagonal` evaluates its norm, complex diagonal, and
  imaginary part at `lambda=rho(1-rho)`.
- `real_root_diagonal_forces_line` uses only this eigenvector's real
  diagonal, not a global self-adjointness or Gram-preservation requirement.

The formal theorem is in a complex Hilbert realization. The monograph
initially names a nuclear locally convex space. The concrete realization,
compactness of its resolvent, and arithmetic-zero-to-pencil-singularity
passage still have to be verified in compatible spaces. The file does not
define a placeholder Fredholm determinant or take the determinant identity
as an axiom. Its explicit analytic inputs are not proved merely by the
checked downstream vector calculation. This distinction preserves the
source construction without declaring its unformalized claims established.

## Explicit Kernel-Response Calculation

`KERNEL_ROOT_CONSTRUCTION.md` now carries out a construction from the
normalized boundary limit of the maintained kernel. It computes the
unaveraged scalar response, its Casimir, and its exact noncompact
reproducing return. The return is holomorphic and reproduces, but the
same scalar Casimir acts on it by zero rather than the original parameter.
This is a test of that specified realization, not a substitute requirement
of full transport equality or a no-go theorem for a larger response space.

`lean/KernelRootConstruction.lean` also constructs the manuscript's full
radial series at every actual arithmetic root. Its Casimir action follows
from the differential expression and the unique normalized coefficient
recurrence, not a diagonal action assigned to `Finsupp.single`. The full
analytic integral calculation is recorded as a written proof, with numerical
quadrature diagnostics; it is not represented as an already formalized
analytic theorem. The unchanged RH endpoint still needs a realization in
which the same closed vector has the required imaginary Casimir diagonal.

## Application of the Original DRK Manuscript

The original source is `papers/distinguished-reproducing-kernel/tex/main.tex`,
not only the later FPL hybrid. Its results "Admissibility follows from the
datum" and "Exact closure only evolves admissible states" apply to a
realized closure event. Its kernel-state lemma gives finite, nonzero sections
on that realized branch. These results should be used once the event and its
analytic realization are constructed; they are not independent requirements
to reprove after that construction.

The attempted Lean application stops earlier. The existing formalization in
`Drk/Papers/DistinguishedReproducingKernel.lean` has the following signatures:

- `DRKEquation` takes the transform, input, basis, output, coefficient-one
  proof, and closure equation as fields. It does not construct the event from
  an arithmetic zero.
- `admissibility_follows_from_datum` also takes
  `hClosureValueGeneratesArena`, which connects the closure equation to a
  supplied analytic-admissibility predicate.
- `closureAdmissible_kernel_states` takes membership of the sections in the
  maintained basis, branch-local finiteness and nonzeroness, and normalization
  independence. It propagates these facts through the exact output.
- `closure_forces_nonzero_diagonal` additionally takes the branch-local rule
  connecting the realized section to its nonzero diagonal. It is not an
  operator-symmetry theorem for the Casimir.

The actual arithmetic construction in `SpectralCompatibility.lean` provides
`ArithmeticRoot`, `rootVector`, and the proof `rootVector_ne_zero`. Their
definitions use the complete arithmetic zero set and finite-support basis
vectors. They do not provide a `DRKEquation`, a realized analytic event for
that vector, or the kernel-state identification needed to apply the original
theorem. `Drk/Papers/Arithmetic.lean` is likewise schematic at this interface:
`drk_closed_statement_from_basis_witness` requires both the basis witness and
the interpretation of its output as the desired statement.

Consequently importing the original theorem does not yet discharge the
root-readout premise. The original Lean development is a conditional
formalization of this analytic passage, not a completed construction waiting
only for an import. The RH manuscript's `thm:generated` asserts the needed
realized event after its graph lift, but the checked graph-lift calculation
does not supply the event's analytic realization.

No root is rejected by this audit, and no full Gram, orbit, or operator
identification is added to the target. The existing rootwise criterion remains
unchanged. The attempted application has not been completed: no closure
witness is defined by returning a predetermined packet, and no branch-local
analytic premise or Casimir symmetry claim is imported as an axiom.

## 1. Retained Closed Readout

The source claims are in `main-grassroots-drk-spectral-closure.tex`:
`thm:faithful`, `thm:graphlift`, and `thm:generated`. The earlier
`main-zeta-gamma-inseparable-positive-root-confinement.tex` makes the
corresponding claim in `thm:noonefaceroots`, using
`def:inseparablepositiverootadmission`.

The checked arithmetic construction already covers every nontrivial zeta
zero and supplies a nonzero root vector. The newly extracted
`graph_transport_root_response` also proves that an invertible readout
retains that vector. Its readout is a supplied linear equivalence, not a
constructed native compact inclusion. No isometry is assumed or needed for
this algebraic calculation.

The additional assertion that these vectors are successful native closure
outputs is made in the final paragraph of `thm:generated`: determinant-root
generation is identified with generation by the maintained kernel, and
fixed-point reproduction is then invoked. The earlier arithmetic coverage
proof does not itself establish that identification.

## 2. Arithmetic Response Identification

The source equations `rootcoremap` and `transportedpencil` construct a
response by conjugation. Applied to the arithmetic Casimir, their algebra is

    C_transport = R C_arithmetic R^-1
    C_transport v = 4 rho (rho - 1) v.

`graph_transport_root_response` now proves this calculation in Lean and
computes its actual diagonal:

    inner(v, C_transport v) = 4 rho (rho - 1) norm(v)^2,
    norm(v)^2 > 0.

This proves the response formula for the transported operator. It does not
prove the identity for a separately specified native compact response. The
existing endpoint needs only

    inner(v, C_native v - C_transport v) = 0.

Thus full operator equality is not being demanded. This weaker, rootwise
identity is precisely the existing `hresponse` clause.

## 3. Native Hermitian Diagonal

`main-zeta-gamma-cross-packet-reproduction.tex` proves Hermiticity for the
reproducing projection and geometric self-adjoint operators in its section
on Hermitian symmetry. `main-off-diagonal-closed-response.tex`,
`thm:forced`, derives a unitary response on an admitted global positive
range; its hypothesis is the construction of that range. These results
concern their stated operators and admitted vectors.

The main manuscript's `thm:rootcovariance` attempts to join this native
structure to the arithmetic action by projecting the common graph action.
Projection gives the conjugated action on the readout range. To identify it
with the independently kernel-generated action, the hypotheses of
`thm:corerigidity` must apply to both actions: the same node action and
commutation with the same response generation. The proof does not establish
those hypotheses for the arithmetic-root action. Calling both actions
`U_C` does not establish their equality.

The earlier `def:inseparablepositiverootadmission` similarly includes the
intertwining identity together with native unitarity. Its subsequent
confinement proof uses both, but does not construct the required native
realization.

The explicit earlier isometry has also been checked:
`main-dual-map-reproduction-preservation.tex`, `thm:Pi` and
`thm:transport`, really transports reproduction and a unitary action from
the admitted ball space into the compact tensor range. Its section on
arithmetic root admission still requires an arithmetic root state in that
source space. Its equation `actiondifference` also computes that this
transported action is not the natural compact Cartan action: the latter
fixes the grade-zero constant, while the transported generator sends it to
`-sqrt(3) E_(1,0)`. This does not exclude a different carrier; it prevents
silently identifying those particular actions when combining the sources.

The new `graph_transport_hermitian_iff` checks the exact issue in Lean:
for a nonreal root, the conjugated arithmetic response has a Hermitian
diagonal if and only if `Re(rho) = 1/2`. Its positive norm and correctly
transported eigenvalue are already derived in the preceding theorem.
This is an equivalence, not a proof that the diagonal is Hermitian.

The imported companion now formalizes the earlier generator calculation as
well: `C = 4 D^2 - I` is Hermitian when `D` is skew. Differentiating an
isometric orbit proves skewness; differentiating its arithmetic root
character proves the Casimir response. `native_diagonal_of_shared_orbit`
combines these two derived consequences with the existing diagonal theorem.
It requires the same native orbit and its root-character identification,
not separate assumptions of Hermitian closure and Casimir compatibility.
It is a sufficient route from the earlier orbit construction, not a new
requirement on the weaker RH endpoint. The source trace above explains why
that native root-orbit identification has not yet been instantiated.

## Result

The earlier texts do state the three desired conclusions. Their algebraic
root-retention and conjugation calculations are now recorded explicitly.
I did not find a proof of their simultaneous native realization that can
discharge the remaining Lean premises. In particular, the gap is not global
arithmetic continuation or an omitted width limit: it is the native
Hermitian diagonal for the same arithmetically identified response.

No manuscript claim has been imported as an axiom, and the existing RH
endpoint has not been weakened or given a replacement operator.

## Direct Derivation Attempt in Lean

The new `lean/KernelTransport.lean` tests the concrete node/section route to
the identification. It constructs the cubic kernel vectors as third tensor
powers of `(1,z1,z2)` (conjugated to match the kernel-section inner-product
convention). Their ordinary positive inner product is exactly
`K_+(z,w) = (1 + <z,w>)^3`. The already calculated compact Cartan kernel
identity therefore preserves the norm of every finite section packet.

The source's denominator section is `(1/q,0)` for the nonunits used here.
Multiplication of denominator labels by `a` acts on these coordinates by
`z -> z/a`. Its semigroup composition law is proved directly. But for
`a = 2`, the normalized squared kernel overlap changes:

    overlap(2,3) = (49/50)^3
    overlap(4,6) = (625/629)^3.

The theorem `no_cubic_denominator_isometry` goes beyond comparing raw
norms: it rules out an isometry sending the two original cubic kernel
vectors to arbitrary scalar multiples of their shifted vectors. All
three Gram entries used in its proof are calculated from the native kernel.

This demonstrates failure of that literal readout, not failure of every
arithmetic compact realization. It is not an assertion about an off-line
zeta zero, and it does not identify the denominator shifts with the root
scale group. A different infinite or fiber-valued readout still requires
its own verified arithmetic/native identification. The RH theorem remains
unchanged; no conditional premise has been declared proved by this test.

## Direct Rootwise Derivation: No Orbit Identification

The rootwise endpoint does not depend on the preceding denominator test.
The direct derivation now calculates the response discrepancy without an
orbit, a Gram identity, or a full intertwiner. For the actual proposed
response `C`, the same root vector `v`, and `lambda = 4 rho (rho-1)`, put

    r = C(v) - lambda v.

Lean's `response_diagonal_split` and `response_imaginary_balance` prove

    inner(v, C(v)) = lambda norm(v)^2 + inner(v,r),
    Im inner(v, C(v)) = 8 (Re(rho)-1/2) Im(rho) norm(v)^2 + Im inner(v,r).

These are unconditional identities on an inner-product space. They do not
assert closure or arithmetic/native compatibility.

The manuscript's `rootcoremap` and `transportedpencil` supply the algebraic
conjugated response. Its exact arithmetic diagonal and positive norm are
already proved in `graph_transport_root_response`. The added
`graph_transport_closure_defect` computes its imaginary diagonal as
`8 (Re(rho)-1/2) Im(rho) norm(v)^2`. No assertion that this vanishes is
derived from the conjugation calculation.

On the native side, `thm:reproducingprojection` in
`main-zeta-gamma-cross-packet-reproduction.tex` proves Hermiticity for the
reproducing projection. The following remark explicitly distinguishes it
from the arithmetic spectral response. The proof of `thm:generated` in
`main-grassroots-drk-spectral-closure.tex` invokes fixed-point reproduction
after determinant-root generation. It does not calculate the Casimir
skew diagonal. Its subsequent covariance proof would be sufficient if
established, but that stronger route is not required by this derivation.
The supplied `main-casimir-rootwise-closure-check.tex`, Section 5, itself
leaves the native rootwise Hermitian diagonal unestablished.

`closed_response_discrepancy` calculates the other direction: if the native
diagonal is real, its discrepancy from the arithmetic diagonal has imaginary
part `-8 (Re(rho)-1/2) Im(rho) norm(v)^2`. Hence specifying a real native
response does not silently preserve the arithmetic diagonal.

Only the imaginary discrepancy matters. The added
`riemannHypothesis_of_arithmetic_skew_closure` drops the unnecessary demand
that its real part also vanish. The remaining native conditions must still
be established jointly for the same retained root vector. This is a further
weakening of the sufficient criterion, not a derivation of those conditions
and not an unconditional proof of RH. No source assertion is added as an axiom.
