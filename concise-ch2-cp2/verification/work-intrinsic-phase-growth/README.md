# A compact table test for the paired operators

[GrowthCells.lean](GrowthCells.lean) gives a criterion written with just the compact comparison function \(K:X\times X\to X\), equality and quantifiers over points. The equivalence proof works in the existing [field model](../work-field-witness/ClaudeField.lean). It uses neither a list of candidate geometries nor an assumed complex unit.

## Read the test from the table

Find a constant row \(K(o,x)=e\) for all \(x\), with \(e=K(o,o)\). For each point \(x\), compare its diagonal label \(K(x,x)\) with \(e\). Require that the result be the diagonal of a label returned by a symmetric pair of cells.

\[
\forall x\ \exists u,v\quad
t=K(u,v)=K(v,u),\qquad K(t,t)=K(K(x,x),e).
\]

Here \(t\) abbreviates \(K(u,v)\). This is `SymmetricReturn`. It allows \(u=v\). Separately test for at least one pair \(p,q\) with \(K(p,q)\ne K(q,p)\).

**Theorem** [cell_selection](GrowthCells.lean#L119) says that the two tests together hold exactly when the scalar field with involution is isomorphic to a complexification \(E[i]\), \(i^2=-1\), over a field \(E\) satisfying the project's field laws with trivial involution. In the forward direction \(E\) is constructed inside \(F\) as its fixed elements. In particular this conclusion includes the square closure of sums of two squares in \(E\).

The condition on the symmetric cells matters. [unrestricted](GrowthCells.lean) establishes the same iterated equation without \(K(u,v)=K(v,u)\) in every field model.

## How the calculation works

Write \(h(x,y)=x_1\bar y_1+x_2\bar y_2\). In the affine chart the label is \(((1+h(x,y))^3,0)\). The constant row gives \(e=(1,0)\). Set \(a=1+h(x,x)\), which is fixed and nonzero. A label from a symmetric pair has the form \((s,0)\) with \(\bar s=s\). The requested equation becomes
\[
(1+s^2)^3=(1+a^3)^3.
\]
[Injectivity on fixed scalars](GrowthRead.lean) gives \(s^2=a^3\), so \(a/s\) is a fixed normalizing factor with \((a/s)^2a=1\). In the reverse direction a fixed \(b\) with \(b^2=a\) supplies the label \(s=b^3\) via \(u=(b-1,0), v=e\).

[GrowthRoots](GrowthRoots.lean) shows that normalization for every \(1+z\bar z\) is equivalent to a fixed square root for every \(z\bar z\). Asymmetry supplies a moved scalar. Its difference from its conjugate is a nonzero skew scalar. Dividing by a fixed square root of its norm produces \(i\). The [fixed field](GrowthField.lean) and [coordinate proof](GrowthCoordinates.lean) give a unique representation \(a+ib\) once \(i\) is chosen. The bijection preserves zero, one, sums, products, negation and the involution. The sign of \(i\) remains free. [GrowthSelection](GrowthSelection.lean) proves the converse and an equivalent test using positive cubic reproduction.

## The two signs and the role of the adjoint

On homogeneous vectors \((t,w)\), the earlier [operator identities](../work-intrinsic-product-cycle/CycleForms.lean) give the two generators
\[
 B_v(t,w)=(h(w,v),tv),\qquad C_v(t,w)=(-h(w,v),tv).
\]
For the positive Hermitian form the hyperbolic generator \(B_v\) is self-adjoint and the compact generator \(C_v\) is skew-adjoint. With the signed form the adjoint signs interchange. These identities hold even on the constructed real base.

[GrowthMotions](GrowthMotions.lean#L100) constructs **finite** paired transformations for every spatial vector \(v\) from symmetric return. The [boost](GrowthBoost.lean) is self-adjoint for the positive form and preserves the signed form. The [compact rotation](GrowthCompact.lean) preserves the positive form. Its skew part is \(C_{cv}\). Their first columns are \((a,v)\) and \((c,cv)\), where \(ac=1\). The two signs give exactly the same diagonal comparison at \(v\) and \(cv\). Conversely the availability of the self-adjoint boosts forces symmetric return, even if their linearity is left unspecified. These are homogeneous algebraic identities. There is no analytic exponential or assertion of global completeness in this construction.

[GrowthLift](GrowthLift.lean) and [GrowthExact](GrowthExact.lean) give a second reading of the cell test. Each compact diagonal has a representative fixed by every onto input transformation fixing its label and preserving all comparison values, either in the original order or with a single global reversal. The corresponding points across the two signs can be chosen with exactly the same stabilizer. [GrowthTransport](GrowthTransport.lean) recovers preservation of the negative table from preservation of the compact table. [GrowthDirect](GrowthDirect.lean) recovers the uncubed Hermitian form and scalar multiplication in the order-preserving case. Testing only those transformations makes the lift automatic.

With asymmetry as well, [joint_cycle](GrowthExact.lean#L64) produces the compatible mixed products of generators, orthogonal reversed outputs, four angular directions, phase data and a positive average reproducing the homogeneous cubic. This result uses the two table tests simultaneously.

## Three constructed cases

[GrowthExamples](GrowthExamples.lean) proves each row using a constructed field. The twisted row is an existence theorem. Positive reproduction means a positive average in the project's sense, with the exact affine cubic law. The radial property is the earlier [uniqueness under radial closure](../work-intrinsic-comparison-range/README.md).

| Field | Unique radial closure | Symmetric return | Asymmetric cell | Positive reproduction | Complexification in the stated sense |
| --- | --- | --- | --- | --- | --- |
| Constructed real base | Yes | Yes | No | No | No |
| Countable complexification | Yes | Yes | Yes | Yes | Yes |
| Twist with \(j^2=-\sqrt 2\) | Yes | No | Yes | Yes | No |

[GrowthModel](GrowthModel.lean) proves a natural-number bound by [induction through the tower](GrowthTower.lean) and [transfer to the twist](GrowthTwist.lean). Its single twisted model also has both signed partners, whole comparison, exact return at the marks, six angular directions and the uniform batch result at \(T=1/4\). For each finite batch, all sufficiently late stages of every inhabited history carrying diagonal outputs forward supply a resolving label. This is a statement about the project's temperature test. It gives no derivation of an absolute physical unit or a cosmological cycle.

The countable complex model fails the earlier closed-table condition. Even the conjunction of the two new tests leaves that completion problem open.

## Assumption and declaration inventory

The [cross-project inventory](Propositions.md) links the 40 saved reports and indexes 7,182 distinct theorem statements. Of these, 2,718 have nonempty axiom lists in the older concise audit. None of those occurs in the new proof archive.

The 24 modules introduce [99 named theorems and 19 explicit definitions](Declarations.md). The definitions have the following roles.

| Role | Names |
| --- | --- |
| Bounding the tower | `Limited`, `StageImages` |
| Reading the two tables | `negPoint`, `StableAt`, `StableReturn`, `Preserves`, `DirectLift`, `DiagonalLift`, `SymmetricReturn` |
| Constructing and testing the motions | `fullBoost`, `fullCompact`, `Boosts` |
| Constructing the fixed field | `RealPart`, `val`, `realField` |
| Describing the isomorphism and reproduction | `Coordinates`, `ComplexOverFixed`, `joinParts`, `Reproducing` |

The generic theorems quantify over `Fld F`. This supplies the commutative field laws, an involution, equality decisions as a disjunction, anisotropy for a sum of two norms and closure of norms under sums of two. The given model already uses a plane of ordered pairs, a homogeneous coordinate and a cubic comparison. Deriving that entire presentation from bare reproduction remains open. No premise was added to `Start`, `ReturnsAt` or `WholeComparison`. The three examples are proved without an external field hypothesis. The real and twisted examples show why each of the two conditions in `cell_selection` needs justification.

The [audit](growth-audit.json) contains full statements and transitive dependencies. Its 156 local declarations include 38 compiler-generated proofs, for 137 theorem declarations in all. The main selection theorem uses 3,459 declarations in its own dependency closure. No Mathlib, named Lean axiom, quotient primitive, or historical family-classification module is used in the proof archive.

## Verification

The [clean rebuild](verify.log) compares the proof archive and audit with the saved versions byte for byte. [Detached replay](CheckGrowth.lean) checks 13,906 declarations including 10,005 proofs in an initially empty Lean 4.29.1 kernel environment with zero imports and trust level zero. For every proof, the checker verifies both `VerifiedBit` and `Range.Early` on the constructed table, on the countable complex model, and universally under `WholeComparison`. This includes the recording rules themselves. Each record uses the proof of the full proposition with its hypotheses intact. Recording a conditional theorem cannot discharge its premises. Lean's kernel and type theory remain the underlying verification framework.

Run `python3 -B replay.py` here for detached replay and the negative control that replaces the proof of `cell_selection` with `Prop` in memory. Set `CONTACT_LEAN_ROOT` for a relocated copy of the pinned toolchain. The detached checker imports Lean to run its verification code. Its proof environment starts empty. Run `python3 -B check.py` for a clean source rebuild in the separate concise development with its sibling suppliers. `PhaseGrowth.zip` includes the local sources, inventory, proof archive, pins and checker.
