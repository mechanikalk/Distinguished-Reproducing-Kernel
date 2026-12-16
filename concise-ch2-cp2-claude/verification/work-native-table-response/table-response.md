# Why the two readings give a single fixed output

## What goes in

All labels live on the same carrier as the points. Write \(K(x,y,z)\) for membership of \(z\) among the labels of \((x,y)\). The incidence relation is
\[
  Q(x,y) \iff \exists z,w,\ K(x,y,z)\ \land\ (\forall v,\ K(z,v,w)).
\]
In particular, no external incidence table is supplied. A radial pair consists of equal points or points with no common incident neighbor. A probe compares the incidences obtained as the second point moves under a radial dilation. Equal probe responses mean agreement for every such dilation.

[MotionData](NativeTableResponseMotionData.lean) asks for three things.

1. The marked relation \(Q,e,f,o\) satisfies [LocalSpine](../work-native-pencil-orbits/NativePencilOrbitLocal.lean). This includes an origin with uniqueness, a nonorigin unit, the transverse axis test, the pencil and reversal rules, an axis exchange, orbit and slide conditions. These are substantive geometric restrictions.
2. Some entry anywhere in \(K\) has a label.
3. Each axial representative of a probe class generates exactly the labels of that class by synchronized motion.

For the third condition choose dilations \(U,V\) with \(Ue=x\), \(Ve=k\), and an axial \(y\) such that \((e,y)\) has the probes of \((k,e)\). For each pair with the probes of \((x,y)\), generate labels as follows. Start two points at \(e,e\). Advance the first by adjoining its image under \(UV\) or \(VU\), choosing the order anew each time. Advance the second by adjoining itself. The first point is an accepted label precisely when it occurs at a stage where the second labels \((e,e)\).

[Path](NativeTableResponsePath.lean) expresses finite generation by closure under the two advances. [Advance](NativeTableResponseWalk.lean) uses IntrinsicSum, defined by the existence of a total relation with origin and compatibility laws on matching probes. Thus the rule constrains composition and addition in relational terms. It does not take a scalar addition function as a parameter. The raw definition audit has no Nat, Bool, scalar operation graph, Gram measurement, area or prescribed power.

## Joint consequences

[Reducing to the marked column](NativeTableResponseMotionData.lean) gives an occupied diagonal cell. If the unit itself were an accepted stopping value, the initial state would label every cell by the unit. That would force an incidence at the origin. This excludes the empty path. The resulting [constant row and anchor](NativeTableResponseUnpinned.lean) come from the two fixed multipliers \(1\) and \(0\). In particular the additive opposite of the unit is incident with the unit.

[Clock uniqueness](NativeTableResponseClock.lean) works by cancelling one doubling at a time. Separation of the generated marks prevents a nonempty sequence of doublings returning to the unit. Every permitted stopping value yields a unique label on the marked column at that clock position. This proves totality, even when different stopping values are accepted.

A second argument imposes commutativity without choosing a stopping length. In scalar notation, the two possible multipliers are \(h=1+xk\) and \(b=1+kx\). [Replaying the prefix](NativeTableResponseMixed.lean) with the first multiplier gives a penultimate value commuting with \(h\). The alternative final step must also give a label in the same probe class. On the marked column each such label commutes with \(h\). Cancelling the prefix in the nonzero case gives commutation of \(xk\) with \(kx\). The proof handles a zero multiplier separately.

[Shifting one input by the unit](NativeTableResponseMiddle.lean) now makes \(c=xk-kx\) commute with both \(x\) and \(k\). Thus \(c\) commutes with \(a=xk\). Applying the same condition to \(a,k\) makes \(ck\) commute with \(a\). For nonzero \(c,k\), cancellation in \(c(ka)=c(ak)\) forces \(xk=kx\), contradicting nonzero \(c\). The [remaining cases](NativeTableResponseCenter.lean) give the same equality directly. The proof of MotionData.comm has no dependence on the anchor, output functionality, area measurement or calibration.

## Quadrance and spread

Write \(H(x,y)=1+\langle x,y\rangle\) in the recovered coordinates. Let \(u=H(x,x), v=H(y,y), a=H(x,y), b=H(y,x)\). The ordered area of the two rows of the Gram matrix is \(uv-ab\). In the convention of this project the two compact readings solve
\[
   q(uv)=uv-ab,\qquad t(uv)=ab.
\]
The denominator is nonzero. The prior [Gram and projective proofs](../work-native-polar-transport/polar-transport.md) give existence, uniqueness and equivalence with the proportion construction. Here spread means the complementary point-pair ratio \(t\), with \(q+t=1\). The compact readings are defined on every pair. The other sign retains its domain condition.

[Extraction](NativeTableResponseExtract.lean) uses the constant row and its unique label to obtain exactly those relations from the candidate. [Recovery](NativeTableResponseRecovery.lean) works with either entire relation \(A\), with no tag indicating which one. Contact is read by asking whether the label at a pair is attained but missing from some row. The diagonal and missing values recover the unit.

Using the resulting contact geometry, the ordered areas formed from the following pairs give the requested operations.

| First vector | Second vector | Result |
| --- | --- | --- |
| \((x,0)\) | \((0,y)\) | \(xy\) |
| \((x,y)\) | \((1,1)\) | \(x-y\) |
| \((x,y)\) | \((-1,1)\) | \(x+y\) |

The inverse graph solves \(xy=1\) for nonzero \(x\). Powers use iterated multiplication on exponents generated by unit steps. The two idempotents give the bit values, with conjunction \(xy\) and disjunction \(x+y-xy\). All are graphs on the axis. The proofs use Lean's logic to reason about the graphs.

## The fixed point and its scope

[Remeasure](NativeTableResponseRemeasure.lean) takes only the reading \(A\). It infers contact and unit and ranges over the admissible marked frames. The measurement is the ratio of the transformed area to a nonzero reference area, using two finite secants. If no chart exists the output is zero. The [projection](NativeTableResponseReturnMap.lean) has the same incidence and both of the original readings. Applying it again with either reading leaves every output unchanged.

For a motion table the following tests are equivalent.

* The table satisfies the prior compact datum.
* It reproduces its labels from its complete quadrance relation.
* It reproduces its labels from its complete spread relation.
* The set of labels at \((e,e)\) agrees with the set obtained by either remeasurement.
* Its diagonal passes [one reference area test](NativeTableResponseSelection.lean). The resulting path has exactly three advances.

For the last test the tangent at \((e,e)\) sends the ordered basis to \(4e,2f\). The resulting area is \(8\), three doublings from the unit. In the fixed-point formulation this length is derived. The choice of the finite-secant reconstruction is substantive.

[Uniqueness](NativeTableResponseOneReading.lean) holds among motion tables sharing a whole reading on the same carrier. It identifies the origin, unit and all labels of the fixed table. It does not identify a preferred transverse mark. The [alternative construction](NativeTableResponseLimits.lean) starts from any passing table \(H^3\). The uncubed \(H\) has the same incidence, constant rows, pole test, transports, actions, quadrance and spread. It stops at the first advance. Its reconstruction is \(H^3\), so it fails exact reproduction. This is a conditional construction from an existing solution.

The supported reports fold these implications into the earlier checker. The reverse implication of the support theorem extracts existing input evidence. The proof leaves open why primitive reproduction should force the local geometry, synchronized motions or this particular reconstruction law. It also leaves open global existence and uniqueness of the full complex compact dual across carriers.
