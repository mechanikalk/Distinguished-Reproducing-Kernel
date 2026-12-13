# From projective comparisons to a self-reproducing table

## A calculation at two cells

Call the distinguished origin, unit and transverse points \(o,e,f\). Write \(P\) for the pairing recovered from incidence and \(H(x,y)=1+P(x,y)\) for the shifted comparison. In the compact convention used here the two readings are

\[
 t(x,y)=H(x,y)H(x,y)^*\,\bigl(H(x,x)H(y,y)\bigr)^{-1},
 \qquad t(x,y)+q(x,y)=1.
\]

Here \(q\) is quadrance and \(t\) is the complementary graph called spread in this development. This convention gives \(t(x,x)=1\) wherever the formula is defined with invertible denominator. The factor order matters during the derivation. The displayed arithmetic is an interpretation of the relations constructed in Lean.

The frame supplies two equal orthogonal directions. The [comparison lemma](NativeProjectiveBalanceRight.lean) and [spread calculation](NativeProjectiveBalanceRaw.lean) give the following values.

| Comparison | Shifted value | Diagonal factors | Spread |
| --- | --- | --- | --- |
| \(o,e\) | \(1\) | \(1,2\) | \(1/2\) |
| \(e,f\) | \(1\) | \(2,2\) | \(1/4\) |

Ask which value \(z\) returns to the unit after the two transfers. [transfer_stop and endpoint](NativeProjectiveBalanceWalk.lean) prove uniqueness from the frame alone. In the recovered arithmetic the calculation reads

\[
  (z\,t(o,e))\,t(e,f)=1,\qquad (z/2)/4=1,\qquad z=8.
\]

The test never asks for the value in the cell \((e,e)\). This matters because a reduced table can have **no entry there at all**. The unit, the two legs and the order of transfer are part of the construction. A proof that primitive symmetry alone prescribes this construction remains open.

## What comes first

1. A ternary relation \(K(x,y,z)\) records possible outputs at a pair. A row is constant at \(z\) if every column admits \(z\). Read \(Q(x,y)\) when \((x,y)\) has an output that is itself the index of a constant row. [Paired.Frame](../work-native-paired-actions/NativePairedActionsFrame.lean) tests the resulting incidences and the symmetries of the table. These ten conditions include a slide, transport, orbit, separation and exchange requirements.
2. Sliding along the marked axis produces the addition graph. An origin-fixing paired action taking \(e\) to \(a\) acts on that axis as multiplication by \(a\). Extend it by zero at \(o\). [Inverses and anisotropy](../work-native-paired-actions/NativePairedActionsLaws.lean) follow from the frame. The paired tests and these moves construct [Ratios](../work-native-paired-actions/NativePairedActionsRatios.lean). [frame_ratios](NativeProjectiveBalanceMetrics.lean) identifies them with the projective metric once the anchor has been proved.
3. For each comparison take \(a=P(x,y)\). [Step and Track](NativeProjectiveBalanceSteps.lean) start the two components at the unit. Advance the first by sliding \(x\) by the image \(ax\). Advance the second by the same rule with multiplier \(e\). In scalar notation the step is \((x,y)\mapsto(x+ax,y+y)\). [Walk](NativeProjectiveBalanceWalk.lean) asks for a positive number of simultaneous steps ending with the second component passing the two transfers above. It returns the first component.
4. [reached_cube](NativeProjectiveBalanceDuration.lean) constructs the three-step path. The converse uses the anchor to exclude competing outputs. The [orbit argument](NativeProjectiveBalanceOrbit.lean) derives the anchor below. Consequently the response is \(H(x,y)^3\). The raw rule quantifies over relations closed under the step. It has no numeral for the number of steps, cube operation or supplied scalar field.
5. The reverse calculation now starts with **one complete metric graph**. [Stable.both and Stable.arithmetic](NativeProjectiveBalanceAxis.lean) prove that quadrance alone and spread alone suffice. The [decoder](../work-native-paired-actions/NativePairedActionsReturn.lean) reads incidence and the unit from the input graph and reconstructs the table. [Calculates](../work-native-paired-actions/NativePairedActionsArithmetic.lean) compares the resulting seven graphs with the originals. Subtraction solves an addition equation. Powers use exponents reachable by successive unit steps. Conjunction and disjunction act on the two idempotent points by \(xy\) and \(x+y-xy\). Reciprocals are two-sided on the nonzero axis.

This separates constructing the operations from the geometry and recovering them from a single reading. The decoder receives neither a channel name nor externally chosen marks. A complete graph on the same carrier is essential to the stated result.

## Which joint constraints suffice?

Let \(J\) denote the response of \(K\). Start with the frame on \(K\).

* **Reflection** asks that whenever \(x\) is radial to \(e\) in the original geometry, incidence of \(x\) with \(e\) in \(J\) implies that incidence in \(K\). The [proof](NativeProjectiveBalanceOrbit.lean) constructs the origin row and the incidence at the additive opposite of the unit in the response. Reflection at this point supplies the anchor. All incidences then agree in both directions.
* **Orbit** asks that the active axis of \(J\) be the orbit of its unit under paired actions. Given reflection, [stable_orbit](NativeProjectiveBalanceAxis.lean) and [stable_actions](NativeProjectiveBalanceOrbit.lean) show that this is equivalent to every paired action of \(K\) surviving in \(J\). Centrality in the response forces scalar commutativity. The resulting response satisfies the earlier compact datum.
* **Uniqueness** holds up to pointwise agreement. [stable_exists](NativeProjectiveBalanceAxis.lean) characterizes stability by the existence of a fixed table with the given marks and incidences. [Stable.shared](NativeProjectiveBalanceSelection.lean) allows the marks and the original tables to differ. A shared metric reading forces the same unit, origin, incidence and response. [Stable.closure](NativeProjectiveBalanceSelection.lean) proves the next response is identical and the partner under the earlier dual closure is unique. The carrier and transverse mark have no general uniqueness theorem here.

## Which original labels return?

Stability determines the response. Exact return of the input is a further question. [Fixed](NativeProjectiveBalanceReturn.lean) is equivalent both to the earlier compact datum and to [Whole](NativeProjectiveBalanceCharacterization.lean). The latter combines the frame with four [tests](NativeProjectiveBalanceRules.lean).

* Local changes of one argument within the corresponding pencil preserve outputs.
* Each occupied radial unit-column entry follows the simultaneous steps to some reference label.
* For every equal orthogonal pair, transferring the first diagonal label through the two spreads gives a common value. The origin forces this value to be the unit. [Balanced.unit](NativeProjectiveBalanceTriangles.lean) then forces the correct reference value.
* Each radial unit-column cell has an output.

On the prior synchronized motion hypotheses, conservation alone is equivalent to the remaining label condition. For a check on this distinction, start with any compact datum. The [uncubed comparison](NativeProjectiveBalanceObstruction.lean) has the same readings and paired symmetries, including survival after reduction. It fails conservation and exact reproduction. Expanding its reduction recovers the original compact datum. This comparison is conditional on having a datum to start with.

## Removing the marked inputs

[Extract and Expand](NativeProjectiveBalanceAutomatic.lean) take tables as their sole arguments. Extraction keeps output labels named by the index and output of a constant row. On a fixed table these are exactly the origin and unit. Expansion ranges over compatible frames. [Fixed.expand](NativeProjectiveBalanceBinary.lean) proves it recovers every label from this reduction. [ReproductionLaw](NativeProjectiveBalanceExpression.lean) characterizes the full class by a compatible frame on the reduction, exact expansion and one-way survival of paired actions.

[Returns](NativeProjectiveBalanceCorrespondence.lean) tests the opposite round trip on a reduced table. [returns_iff](NativeProjectiveBalanceInverse.lean) proves it characterizes precisely the reductions of full solutions. [Returns.unique](NativeProjectiveBalanceCorrespondence.lean) gives the unique full table and [Returns.both](NativeProjectiveBalanceArithmetic.lean) derives both arithmetic reconstructions despite the missing reference cell.

## What has folded back

[ProjectiveBalanceReport](NativeProjectiveBalanceReport.lean) packages conditional propositions including the preceding report. [supported_projectiveBalance](NativeProjectiveBalanceSolution.lean) recovers the earlier criterion from the supported evidence and supplies the report at each accepted level. [Stable.solution and Returns.solution](NativeProjectiveBalanceDual.lean) reach both closed drawings with coverage and settling on the represented flag plane. Those two conditions enter after the geometric arithmetic.

The formal results still use a carrier, Lean's logic, and explicit relational tests. They do not prove that bare reproduction forces the frame, these transfer and orbit rules, full scalar completion or a unique realization of the complex hyperbolic and compact projective planes. A checked proposition about a recovery rule preserves its hypotheses. The [audit](README.md) records declaration dependencies separately from those mathematical hypotheses.
