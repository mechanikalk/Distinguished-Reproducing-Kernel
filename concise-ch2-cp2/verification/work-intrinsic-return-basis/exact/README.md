# A compact comparison and the 35 historical statements

[Joint theorem](Joint.lean#L41) · [Geometric criterion](Joint.lean#L103) · [Direct calculation](Gate.lean#L43) · [Historical inventory](exact-index.md#conditional-kernel-replay) · [Audit](exact-audit.json)

## The surviving rule

The joint proof takes quotient soundness at universe 1 as its only foundational premise. It uses neither propositional extensionality nor classical choice. This is a result about the historical carrier of complex numbers defined using Mathlib's real Cauchy quotient. The main intrinsic proof uses a separate carrier.

Let \(A\) be the conjunction of the [35 historical theorem statements](Joint.lean#L4). The list covers all 27 open statements whose repaired types still reach only quotient soundness and the eight open statements whose repaired types have empty axiom lists. Under the stated rule, Lean proves that each of these conditions is equivalent to \(A\).

* One mixed comparison changes when its two points are reversed.
* The historical constants \(1\) and \(0\) are distinct.
* The eight statements with clear types all hold.
* Any single one of the four [nonvanishing statements](Joint.lean#L85) holds. The earlier nonvanishing theorem for the two sign choices works as well.
* Some binary relation on the historical two-coordinate carrier has an isolated point and an edge.

For the last implication, an isolated row and an edge force two points to be distinct. If \(1=0\), multiplication sends every complex scalar to zero, and function extensionality obtained from quotient soundness then identifies every point. Conversely the relation saying that the two orders give unequal readings has an isolated origin and a witnessed edge. This test uses only a small part of the desired geometry. It does not recover a whole incidence law from the existence of those two rows.

## Where the inequality is checked

The [formula](Gate.lean#L7) expands the compact cubic directly with the historical complex operations. The equality of the explicit conjugation and Mathlib’s star is checked during comparison by reflexivity. The isolated proof uses the explicit formula.

\[
 K(x,y)=\big(1+x_0\overline{y_0}+x_1\overline{y_1}\big)^3 .
\]

Take \(x=(i,0)\) and \(y=(1,0)\). The two imaginary coordinates reduce to classes of the rational constant sequences \(2\) and \(-2\). Assuming \(1\ne0\), the earlier readback lemma turns equality of classes into equivalence of sequences. Tolerance one gives a contradiction. Conversely any unequal outputs rule out the collapse of all complex scalars. This argument uses an explicit pair over the already defined historical complex numbers. It does not construct the complex field from a relation.

## Scope of the verification

The [replay](Verification.lean) checks the 35 full types in order against the original declarations, including any extracted proof arguments. The direct checks of each original statement require exact type and universe agreement. For the conjunction all 35 components match exactly after expanding the generated proof constant in the affine tail identity. No kernel conversion was needed. The [discharge program](Discharge.lean) substitutes explicit proof arguments through all affected declarations. Restoring those arguments must reconstruct each original type and value. Corrupted proof controls are required to fail.

The earlier individual proofs are retained as controls. Of those, 30 reach quotient soundness only, four reach propositional extensionality only, and one reaches both. The joint equivalences use the geometric input to supply nonvanishing instead. The isolated replay checked 8,663 declarations including 5,377 proofs at trust level zero with zero imports. No unconditional historical credit is claimed. The kernel still uses primitive quotients and selected historical definitions from Mathlib and Drk.

## Rechecking

Keep the pinned parent archive `../DualChart.zip` in place. The saved evidence needs only Python. A fresh check also uses the historical compiled workspace and Lean 4.29.1.

```sh
python3 -B check_exact.py
ulimit -s 65520
python3 -B replay_exact.py
```
