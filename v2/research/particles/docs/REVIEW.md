# Review of *Particles as Compact Dual Modes*

Reviewed October 26, 2026. Source: the user-supplied June 2026 PDF, 23 pages,
SHA-256 `142811b26f6533192ea371027cc8186215fa23a1e185867201e17c75419bd4c9`.
All pages were read by text extraction; pages 2, 8, 10, 11, 16 and 17 were
also rendered and inspected to check consequential signs and formulas.
The section, theorem and page locators below refer to this frozen version.

## Assessment and recommended approach

The paper has several formalizable components: determinant bookkeeping,
finite representation arithmetic, scalar-descent obstructions, Schur
complements, radial depth identities, null-cone algebra and threshold signs.
It also contains identification steps which do not follow from the stated
arguments, and some mutually incompatible formulas. Building Lean around
those identification steps as assumed structure fields would check their
consequences without validating the paper's derivation.

The best next step is to connect a precise particle carrier to the actual
selected kernel and its return. The recent spectral work is useful precisely
because it distinguishes the kernel sections, their generator, their scalar
symbols and independent readout parameters. Those distinctions must survive
the particle extension. A three-dimensional homogeneous carrier does not
by itself give three particle generations, just as a finite spectral
calculation does not identify an independently introduced spectral parameter.

The new Lean package establishes the reliable finite components and provides
explicit audit examples. These examples test individual implications in the
paper; they are not claimed as counterexamples to the full recursive datum.
The outstanding requirements below are obligations to derive from the same
construction, not proposed extra physical axioms.

## 1. Reconcile the kernel and the four carriers first

**Definition 2.1, pp. 1-2 and §16.** The PDF uses

\[
K_\varepsilon(z,w)=(1-\varepsilon\langle z,w\rangle)^{-3}.
\]

For its compact sign this is the inverse cubic. The existing Lean compact
section kernel is instead `(1 + overlap z w)^3`; the noncompact kernel is
`((1 - overlap z w)^3)⁻¹`. This is a substantive discrepancy.

At `z=w=(1/2,0)`, the two compact values are respectively `64/125` and
`125/64`. For the PDF's inverse cubic, the two-point Gram matrix on `0` and
`(1/2,0)` has quadratic form `-61/125` on coefficients `(1,-1)`. Thus it
cannot be the positive scalar reproducing kernel used for the established
compact Hilbert carrier. `KernelAudit` proves these exact statements.

The inverse expression could be intended as a local metric weight or a dual
bundle representative. If so, define that object and its transition law
separately, and prove its relation to the positive section kernel. Do not
replace the exponent silently. The new package preserves the established
kernel and records the literal PDF formula separately.

If the intended object is the established section kernel, a possible unified
notation is `(1-epsilon*overlap)^(-3*epsilon)` for signs epsilon in {+1,-1}.
That is a proposed manuscript correction, not a change made to the frozen PDF.

Four spaces must remain distinct:

| Space | Complex dimension | Existing role |
| --- | ---: | --- |
| Homogeneous coordinate carrier | 3 | Lines defining CP2 |
| Tangent label carrier | 2 | Intrinsic local generator and first jets |
| Full cubic kernel section space | 10 | Actual compact sections and finite return spectrum |
| Radial degree-symbol space | 4 | Degree-projector coherent symbols and native radial response |

`Foundation.carrier_dimensions` checks these dimensions. The inherited native
radial calculation gives `4 A² - I = C` on the four-dimensional symbol space.
The actual ten-section quarter return has its own spectrum. Neither operator
has been identified with the paper's new three-dimensional depth return.
The symmetric-cubic carrier also must not be replaced by the fundamental
three-dimensional representation merely because both arise from CP2.

**Definitions 2.2-2.3 and Theorem 8.2.** Cartan compact-dual continuation
maps between two real forms. Multiplication by `i` squares to `-1` in a common
complexification; it is not automatically a real involution. The real
reflection `diag(-1,1)` on the comparison plane does preserve the Lorentz
form and swap its null lines; `ResponseAlgebra` proves that conditional
linear algebra. Deriving this reflection from the actual carried duality is
a separate task. The upstream four-event return is not an implicit proof of
the required involution or its fixed-locus interpretation.

## 2. Symmetry, representation content and charge

**Theorem 3.1 and §6.** A stabilizer is a subgroup of the ambient symmetry
group; a homogeneous space alone does not supply two independent commuting
actions of that group and its stabilizer. An associated bundle, a separate
frame action, and a proof of how these act on the same mode are needed.
Similarly, calling two copies of C2 “tangent” and “internal” does not establish
independent spin and weak actions. The isotropy action on the tangent frame
is already related to the same stabilizer. A spacetime spin interpretation
also needs its own geometric identification.

The full-mode milestone now constructs the normalized packet and proves that
the component action preserves it exactly for the shared U(2) subgroup. It
also constructs the compact comparison orbit, with a proved free action of
the entire comparison group and a unique equivariant successor extension.
This orbit strictly enlarges the normalized packets. Its construction does
not assert that independent placement was already present in the original
state, or that this orbit supplies a spacetime spin or selected particle space.

Keep global groups precise: `U(2) = SU(2) × U(1)` is a local/Lie-algebra
description, not the faithful global product; its usual global presentation
has a Z2 quotient. Also distinguish SU(3) acting through its center from its
effective projective action. These issues matter when deriving a global Z6
quotient rather than merely identifying a Lie algebra.

**Theorems 7.2-7.3, updated after the carrier/quotient milestone.** The
existing constructor now supplies the explicit shared covariance action
`U -> (diag(U,1), U)`. Both determinants are `det U`; its natural comparison
character is `det A / det B`. Conjugating the unitary frame yields the
product convention `det A det(conj B)`. The action law, regenerated frame,
phase character and successor covariance are checked in Lean.

The covering map `(A,B,z) -> (z^2 A,z^-3 B)` is now a proved-surjective
homomorphism onto the product-determinant subgroup. Its entire kernel is
calculated, proved central, and proved isomorphic to Z/6Z. This completes the
abstract quotient calculation for the automorphisms of the determinant
comparison. It adds no determinant-lock hypothesis to the underlying state.

The distinction between comparison symmetry and normalized state symmetry
remains essential: Lean proves that the shared U(2) covariance image is a
**proper** subgroup and is **exactly** the subgroup preserving the full
normalized mode under the specified component action. The larger group acts
on the constructed compact orbit, which is a proved proper extension. This
action carries every frame, return and section slot, preserves the placed
compact kernel, and commutes with the uniquely extended successor. The cover
has exactly Z/6Z as its action kernel. See
[FULL_MODE_ACTION.md](FULL_MODE_ACTION.md) and
[CARRIER_Z6_DESCENT.md](CARRIER_Z6_DESCENT.md) for the constructions and scope.
The quotient is currently formalized as a group isomorphism; physical mode
selection and smooth bundle geometry remain separate obligations.

The Z6 quotient is a mathematically meaningful global choice, but should not
be described as the uniquely established experimental global form of the
Standard Model. Tong's primary analysis distinguishes the possible quotients
and their line operators: [Tong, 2017](https://arxiv.org/abs/1705.01853).

**Theorem 5.1.** Restriction `3 = 2 + 1` is useful branching data, but it
does not select the listed direct sum with exactly two `(3,1)` rows, one
`(1,1)` row and an optional second singlet. The Cartesian product of the two
listed sets of labels supplies four types, not those multiplicities. The
number 15 is correct for the displayed list; `ChargeArithmetic` checks the
arithmetic, not selection of the list. Chirality, anomaly conditions, and the
absence of other admissible representations remain distinct obligations.

**Definitions 7.4-7.5.** The texture `w` has no supplied selection rule. The
four desired charges follow if one chooses `w=2t-1` for these rows; that
choice is explicit in Lean. Changing `w` by two changes the charge by one.
A quotient congruence alone does not isolate a finite charge list. In the
integer U(1)-weight convention, the central-character condition is invariant
under `n ↦ n+6`. Its representation-theoretic derivation is now checked in `ChargeDescent`
and `TensorCharge`, including explicit line, carrier, frame and bifundamental
representations and the unique descended homomorphism. These results do not
choose a representative of a congruence class or select particle multiplicities. Also separate electric charge `Q` from
hypercharge: members of a weak doublet can have different Q while sharing
hypercharge. For a primary treatment of the distinction between charge
congruences and further selection conditions, see
[Hattori, Matsunaga and Matsuoka](https://arxiv.org/abs/1006.0563).

**Theorem 7.6.** The displayed arithmetic `(1/2)/(8/3)=3/16` is correct.
However, its numerator counts only one weak doublet while the denominator
includes three colored doublets as well as the lepton doublet. If T3 acts on
all those doublets in the usual way, the numerator is 2 and the same
denominator gives 3/4. Both arithmetic statements are checked. Neither is
automatically a physical mixing-angle formula: a common representation,
generator normalization, kinetic form and neutral-mode mass operator must
be supplied and related.

## 3. Color obstruction and the gap

**Lemma 4.3 and Theorem 4.4.** The scalar-map obstruction is valid for an
irreducible nontrivial representation, or for a semisimple representation
with no trivial summand. Merely saying “nontrivial finite-dimensional
representation” is too broad: a direct sum with a trivial summand has a scalar
projection. `ScalarDescent.invariant_scalar_vanishes` proves the irreducible
statement with invariance and nontriviality explicit. Its application requires
the boundary readout to be an equivariant linear map on that representation.
Excluding a source under B1-B3 is then a theorem about that boundary-source
definition; the physical confinement interpretation requires an additional
identification of that test with physical source accessibility.

**Theorem 4.6 and Corollary 4.8.** The radial Hessian at the origin does not
by itself identify the Hessian on every finite SU(3) representation with
`(3/4) C2`. The expression `Theta(exp(tT)v)` needs a map from the carrier
orbit to the domain of Theta and a pullback-Hessian calculation. In a radial
norm reading, a unitary orbit has constant radius, so inserting an arbitrary
representation vector is not that calculation. The additional equality
`H_closed = H_compact-dual` in Corollary 4.8 also needs proof from the same
return.

The coercive estimate in Theorem 4.7 is a sound conditional route. For the
stated SU(3) highest-weight polynomial

\[
C_2(p,q)=(p^2+q^2+pq+3p+3q)/3,
\]

`ColorCasimir` proves `C2 >= 4/3` whenever `(p,q) != (0,0)`, as well as
the fundamental, conjugate and adjoint values. This is polynomial arithmetic;
identification with the actual Lie algebra Casimir and closed operator is
not claimed. Positive values for every type alone would not prove a uniform
gap; the uniform lower bound is the relevant result.

## 4. Response signs, mass and generations

**Principle 7.7, Lemma 7.9 and §14.** A second derivative of a state along
a phase orbit, a Hessian of a scalar contrast, and a self-adjoint response
operator are different objects. Derive the response on the actual carrier
before transferring a sign between them. The four formal jet sectors do not
by themselves constitute a faithful representation of both isometry groups.
Also distinguish diagonal depth from two-point normalized contrast; their
equality needs a specified reference point and normalization.

**Theorem 7.11 and §§8.2-8.10.** The Schur correction is strictly positive
when the coupling is nonzero and `omega²+lambda>0`. It vanishes at zero
coupling; denominator positivity cannot be omitted. Positivity relative to
the bare response does not exclude a zero total response when the bare term
is negative. The lock algebra is formalized with these boundaries. Identifying
nullness with `P_K(delta T_K)=0` still requires computing that derivative on
the same transported state. The proposed nonzero lock-charge also needs
proof: nonzero coupling alone does not prevent its displayed correlation
from vanishing for particular winding/progression data, and the formula
using `kappa⁻¹` needs a separate zero-lock case.

**Theorem 7.12.** The mixed 2x2 characteristic polynomial is correct.
For strictly positive `omega²,mu²` its determinant at zero is
`-omega² mu² - |b|² < 0`, including when `b=0`. Thus decoupling does not
produce a zero eigenvalue of this displayed block. The proof's strict
comparison of the radical with `omega²+mu²` also becomes equality at zero
coupling. A photon may be represented by another operator or a different
definition of masslessness, but that operator and its relation to this
oscillatory eigenvalue must be stated. The same applies to deriving the
four-vector W/Z/photon split from a two-sector matrix.

**Theorem 9.1 versus Theorem 11.1.** Lean proves
`exp(3 log(cosh(r/2))) = cosh(r/2)^3`. At `r=0` this is 1, not 0.
Consequently `m=m0 exp(Theta)` with `m0>0` gives positive mass at zero depth,
in conflict with the universal zero-depth massless assertion. The manuscript
must specify the intended observable and domain: for example, whether the
exponential law applies only to a massive sector. No replacement mass law
has been chosen in the package.

**Lemmas 7.15-7.17 and Theorem 7.18.** Four separate bridges are missing:

1. Construct `Dcd` from the actual returned kernel/readout. Preservation of
   a Hermitian pairing implies unitarity, not self-adjointness. Lean verifies
   `diag(i,1,1)` as a pairing-preserving non-Hermitian return.
2. Prove the coefficient identity `N_CH(k)=c det(k I-Dcd)` with `c!=0`.
   Coincidence of a singularity condition or real root sets is insufficient
   to identify arbitrary cubics, particularly without multiplicities and
   a verified degree/leading coefficient. Fourth-order saturation does not
   automatically guarantee that the cubic coefficient is nonzero.
3. Define “finite readout” precisely. Finite-dimensional representation data
   is compatible with a continuum of projective vectors. G2 cannot silently
   change from finite-dimensional data to a finite set of lines.
4. Derive simple spectrum and prove admissibility/reproduction for every
   eigenrow. Rejecting repeated eigenspaces does not force them to disappear
   from the spectrum. `diag(1,1,2)` is invertible and Hermitian but has only
   one simple eigenvalue; this is checked in `GenerationAudit`.

The quadratic discriminant calculation in Theorem 7.18 is not a cubic
discriminant test. The three-generation conclusion therefore remains open.
The new conditional endpoint states exactly what suffices: the characteristic
identity, three distinct real values, and admissibility of each. The task is
to derive those inputs from the common kernel, not assume them to certify
the conclusion. Corollary 10.1 inherits the same obligations.

## 5. Quantitative proposals and parity

**Proposition 9.2.** A local quadratic well alone does not determine the
level sequence `n(2n-1)`; a spectral operator, its domain and boundary
conditions are missing. The quoted lepton numbers are illustrative data from
this PDF, not freshly verified measurements. The numerical agreement is not
a derivation of the level law or its error. No numerical fit is promoted to
a Lean theorem about particle masses.

**Propositions 10.3-10.5.** At `beta=8/3`, the displayed interior-critical-point
formula gives `rho_*²=1`, the boundary of the chart. Its Hessian expression
has denominator zero and numerator -18, rather than a zero Hessian; from the
interior side it diverges negatively. A boundary transition needs a different
analysis from a regular interior cubic bifurcation. Vanishing of the density
exponent is also not vanishing of geometric depth. The exact substitution
`sin²(theta)=3/16` gives `tan²(2 theta)=39/25`, not `(5/4)²`. These rational
checks are formalized in `ParameterAudit`. Balance `omega²=mu²` and `y=1`
need derivation independently of a name given to the crossover.

**Theorem 12.1 and Lemma 12.4.** A spinor transforms by `-I2` under the
central spin rotation, but `det(-I2)=+1`; its sign is not that determinant.
Likewise real conjugation on C^m has real determinant `(-1)^m`, while the
induced map on the complex line `Lambda^m_C C^m` is antilinear conjugation,
not scalar multiplication by `(-1)^m`. A nonzero real volume vector is fixed.
`ParityAudit` checks these elementary distinctions. If a real orientation
line is intended, define it explicitly and calculate the induced readout.

**Theorems 12.5-12.12.** Odd/even projections are useful once the correct
real representation and equivariance are supplied. Nonzero residue must
survive the readout and the pairing defining the threshold coefficient;
that does not follow just from a nonzero source residue. For a supplied
nonzero real coefficient `a`, exactly one of `T0+a,T0-a` is below `T0`;
this is proved. The existence, sign and physical interpretation of that
coefficient, and the definition of the node functional, remain to be
constructed. The paper already separates this local structural proposal from
a numerical cosmological abundance prediction; preserve that boundary.

**§13 and §15.** Monotone depth is a candidate scale coordinate, but no beta
functions or observation-depth map are supplied. It therefore does not yet
calculate the difference between 3/16 and an observation-scale mixing angle.
The Standard Model, dark-sector and new-pair names in §15 remain physical
interpretations of proposed rows pending the preceding operator/readout
identifications. They are not consequences of the finite algebra alone.

## Recommended first substantial theorem

After reconciling the compact kernel representative, construct the common
carrier/frame action and prove its exact determinant character on the
maintained kernel. Then prove the Z6 quotient and the representation descent
rule on that same action. This provides a coherent, reusable first paper
milestone without depending on the unresolved mass and generation claims.
Develop the depth-return operator in a separate branch of the module graph
and connect it only through explicit intertwiners and normalization theorems.
