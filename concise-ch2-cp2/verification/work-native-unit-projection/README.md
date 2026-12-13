# Locating the hyperbolic interior by projective incidence

The [main result](NativeUnitDecode.lean#L162) recovers the regions and both signs of measurement on a comparison table that passes the [whole-table test](../work-native-total-comparison/total-comparison.md). The [preceding construction](../work-native-paired-measures/README.md) already detected exactly where the opposite denominator vanishes. This extension distinguishes an interior within its domain, gives a compact measurement test for that interior, and proves that the opposite measurement recognizes the same interior from any of its points.

## The incidence tests

Let Q be the symmetric incidence relation extracted from the comparison labels. Incidence at a unit point with its image under a nontrivial turn of order two, up to equality of rows, defines unit contact. A turn covers both source and target, fixes an origin and preserves the comparisons on every live pencil. Unit contact is the boundary test.

* **Interior.** A unit point y with a different incidence row projects to x along the line of x. For live x this says that x and y have identical comparisons with every point on the radial line of x. At the origin the line test drops out.
* **Closed exterior.** There is a unit point incident with an image of x under a half turn.
* **Strict exterior.** The closed exterior test holds and unit contact fails at x.

These [tests](NativeUnitInterior.lean#L14) need no ordered scalars. [project_regions](NativeUnitDecode.lean#L70) shows that a relation covering both carriers and preserving incidence in both directions preserves all three regions. The proof transports a turn, including its nontriviality and its square, through a possibly many-to-many correspondence. [regions_transport](NativeUnitDecode.lean#L91) specializes this to exact label motions of a comparison table. Neither result needs an initially successful return.

## Why the tests work

Write \(N(x)=\langle x,x\rangle\). Order scalar marks by \(a\preceq b\) when \(a+r=b\) for a represented squared norm \(r=z z^*\). Write \(a\prec b\) when in addition \(a\ne b\). [The order proofs](NativeUnitOrder.lean) derive antisymmetry from anisotropy and transitivity from closure under addition. Addition preserves and reflects the comparison. Multiplication by a represented squared norm preserves it, and a live such multiplier also reflects it.

If a boundary point projects to x, write it as \(x+w\). The projection condition forces \(\langle x,w\rangle=0\). Distinct rows make w live. Pythagoras gives \(N(x)+N(w)=1\). Conversely a represented gap can be realized on a perpendicular through x, providing the required unit point. This is [unit_interior_iff](NativeUnitInterior.lean#L66). The [exterior argument](NativeUnitExterior.lean) uses a polar contact and an orthogonal decomposition.

For a compact reading from the recovered origin, let q be quadrance and t the project's two-point complementary spread. Lean gives \((1+N(x))t=1\), \(N(x)t=q\), and \(q+t=1\). Since t is a live represented norm, [unit_placement](NativeUnitCompare.lean#L50) gives exact tests.

| Region | Diagonal comparison | Compact reading from the origin |
| --- | --- | --- |
| Interior | \(N(x)\prec 1\) | \(q\prec t\) |
| Unit contact | \(N(x)=1\) | \(q=t\) |
| Strict exterior | \(1\prec N(x)\) | \(t\prec q\) |

The regions are inhabited and disjoint under the recovered hypotheses. **Exhaustiveness is open.** [unit_coverage_iff](NativeUnitRegions.lean#L77) proves it equivalent to comparability of every pair of represented squared norms. The proof rescales by the inverse of a live norm and realizes the resulting ratio as another diagonal. This avoids assuming a total order.

## Opposite measurements from any interior point

Write \(y=x+w\), \(A=1-N(x)\) and \(B=1-N(y)\). The [product identity](NativeUnitGap.lean#L29) is

\[
 (1-\langle x,y\rangle)(1-\langle y,x\rangle)
 =AB+\langle x,w\rangle\langle w,x\rangle+A N(w).
\]

For interior x, both extra terms are represented norms. [The inequality and equality case](NativeUnitGap.lean#L78) compare the two products even before division. Equality means that x and y have identical incidence rows.

For a defined opposite reading \((q_-,t_-)\) with x interior, [hyperbolic_reading](NativeUnitMetric.lean#L66) proves

\[
 y\text{ is interior}\quad\Longleftrightarrow\quad 1\preceq t_-
 \quad\Longleftrightarrow\quad q_-\preceq 0.
\]

Zero quadrance and unit complementary spread each characterize identical incidence rows. Conversely, every interior pair has a unique opposite reading. Thus [hyperbolic_from](NativeUnitMetric.lean#L86) recovers the same interior from **any** interior base point. These are intrinsic statements in the signed convention of the project. Identifying this structure with the complete classical complex hyperbolic ball still requires a representation and selection proof.

## Which hypotheses enter

[UnitLaws](NativeUnitDecode.lean#L95) follows from the joint geometric tests. The proofs extract the incidence laws, normalization and commuting operations where needed. [GraphRegions](NativeUnitDecode.lean#L136) follows for either complete compact measurement graph. The incidence that the graph detects gives the same regions as the initial table. The graph also reconstructs the original comparisons and supplies arithmetic.

[unit_membership](NativeUnitBook.lean#L49) proves that attaching this report preserves the membership predicate. At each previously accepted level with its numeral, [unit_read](NativeUnitBook.lean#L53) supplies the extended report. [unit_recovered](NativeUnitBook.lean#L57) requires the sweep condition to produce actual tables realizing the incidence of the supported solution. A primitive derivation of the whole-table return procedure and of the remaining support conditions is still open.

## Verification

The [theorem index](theorems.json) records the 63 named theorems and their statements. The [scope file](foundation-progress.json) lists the mathematical inputs and open questions. The [dependency audit](boundary.json) checks the six incidence definitions against an explicit list of 28 declarations, the symmetry proofs against arithmetic and model exclusions, and the key inequalities against any reliance on global comparability. The 57 geometric proofs avoid Nat and the audited coverage and settling assumptions. Of the 63 proofs, 36 avoid Bool, Nat, Int and List together. The six report and membership proofs connect to the indexed solution.

All 80 declarations in [the ownership audit](core-owners.json) have empty Lean axiom lists. No Mathlib or Drk imports occur in the audited entry point. The [kernel driver](KernelReplay.lean) starts each of its three replays with no declarations, no imports and trust level zero. The public proof replay submits 10,475 declarations and the kernel generates 230 additional recursors. These results still rely on the kernel's logic and do not remove mathematical hypotheses.

Use the pinned toolchain with the preceding separate checkpoint available. In this directory run

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B checkpoint.py --dry-run
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```
