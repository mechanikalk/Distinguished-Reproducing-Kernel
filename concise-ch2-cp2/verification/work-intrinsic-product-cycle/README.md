# The two adjoints and their products

[The field calculation](CycleReturn.lean) starts with an arbitrary function \(d\) of directions. It characterizes the joint requirements

\[
 C_{d(v)}B_w=B_vC_{d(w)},\qquad K(d(v),d(w))=K(v,w).
\]

They hold exactly when \(d(v)=cv\) for all \(v\), with \(c^\dagger=-c\) and \(c^2=-1\). The first equality says that changing to the compact generator at either position gives the same ordered product. The second keeps the entire compact comparison, including its scale. [The mixed equality alone](CyclePartner.lean) determines scalarity and skewness. The single entry \(K(e,-e)=0\) then fixes the length. All other entries on **both** sides follow. This tests a proposed compatibility law and identifies its content. Bare return does not imply the joint requirements.

## Which adjoint?

Write \(h(x,y)=\sum x_k\bar y_k\), linear in the first variable. The two homogeneous forms are \(h_\pm((t,x),(s,y))=t\bar s\pm h(x,y)\). Their mixed generators are

\[
 B_v(t,x)=(h(x,v),tv),\qquad C_v(t,x)=(-h(x,v),tv).
\]

* [Forms](CycleForms.lean) fixes the lower block \(tv\) and allows the upper block to be an arbitrary function of \(x\). Infinitesimal preservation forces that block uniquely. Relative to the common positive form \(h_+\), the hyperbolic generator \(B_v\) is self-adjoint and the compact generator \(C_v\) is skew-adjoint. Relative to their respective preserved forms, both are skew-adjoint.
* [Powers](CyclePowers.lean) proves \(B_v^2=P_v\) and \(C_v^2=-P_v\) for a unit direction. \(P_v\) projects onto the time axis and the line of \(v\). The fourth power of the compact generator is this projector. [Finite transformations](CycleFinite.lean) verify inverses, form and cubic preservation, a boost at \((5/3,4/3)\) and a rotation at \((0,1)\).
* [Chart](CycleChart.lean) checks the actual paired rule. At \((1,x),(1,y)\) the compact label is \((1+h(x,y))^3\). The negative label takes the reciprocal of \((1-h(x,y))^3\), with value zero at a zero denominator. Returning the raw negative cube contradicts the rule already at \((-e,e)\). The finite transformations act on homogeneous representatives. Renormalizing representatives can change the exact labels.
* [Commutation](CycleCommute.lean) and [centrality](CycleCentre.lean) show that any function commuting with every \(B_v\) is scalar. Its square being \(-I\) forces skew-adjointness and the exact change of form. Four consecutive changes recover the ordered product for arbitrary directions. The same-direction identity \(C_vC_w=-B_vB_w\) already holds over the real field.

## Test using just the returned table

[Joint](CycleTest.lean) uses only the existing WholeComparison and one incidence test. Reversed entries \(K(x,y)=u,\ K(y,x)=v\) must have linked labels. [At a return frame](CycleLoop.lean) this is equivalent for such outputs to \(K(u,v)=o\). Their product cycle is \(u,-1,v,1\), with \(v=-u=u^\dagger\). There are exactly two orientations. The test is equivalent to the earlier phase datum, and [in field models](CycleModel.lean) to the existence of the function \(d\) above. [Scalar actions](CycleScalar.lean) are checked on all recovered pairings. The [exchange](CycleReflection.lean) and [plane rotation](CycleRotation.lean) exist even without that test.

[The bridge](CycleBridge.lean) connects the result to the earlier motion reports and positive cubic reproduction. A compatible change supplies a positive sum for every homogeneous endpoint. A positive sum supplies a nonzero mixed map. Normalization is equivalent to a fixed scalar squaring to the skew plane's weight. The twisted example in this package tests only nonzero mixed maps. [The examples](CycleModel.lean) prove the joint test and positive reproduction in the constructed complexification, and exclude both in its real base. Both have [radial uniqueness](../work-intrinsic-comparison-range/README.md). Neither analytic completeness nor selection of the analytic pair follows.

## Verification

The [inventory](Declarations.md) lists 119 theorems and 15 definitions in 18 modules. [The report](cycle-audit.json) includes generated declarations and hypotheses. The abstract part is checked separately without field-model constants. The proof archive replays 5,691 declarations including 4,070 proofs at trust level zero, without mathematical imports, axioms or family classification. The checker uses Lean 4.29.1. The compiler and kernel remain trusted. Membership certificates apply to the proved propositions, including their hypotheses. They do not discharge a hypothesis by registering its implication.

Run `python3 -B replay.py` here for detached verification and a corrupted-proof control. Run `python3 -B check.py` with the neighboring sealed suppliers for the clean source rebuild. The archive includes the detached checker, its pins and the proof data.
