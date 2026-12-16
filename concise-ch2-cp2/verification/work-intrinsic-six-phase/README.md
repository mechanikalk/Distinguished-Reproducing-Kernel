# When cubic reproduction forces a quarter-turn

[The four-direction theorem](SixOrbit.lean#L48) and [the six-direction counterexample](SixSelection.lean#L69) separate two possible readings of exact reproduction. For a single angular variable in the cubic, the smallest possible exact rule has four directions. Whenever a field admits such a rule, its four directions form one quarter-turn orbit with equal weights. Another field admits a positive sum reproducing **every** comparison of the plane, yet has no square root of minus one.

## The two generators

In the [paired calculation](../work-intrinsic-product-cycle/README.md), write \(h(x,v)=x_1\bar v_1+x_2\bar v_2\). Relative to the same positive Hermitian form, the hyperbolic generator \(B_v(t,x)=(h(x,v),tv)\) is self-adjoint and the compact generator \(C_v(t,x)=(-h(x,v),tv)\) is skew-adjoint. Each is skew-adjoint relative to its own preserved form. These identities also hold in the real model.

For an arbitrary direction map \(d\), consider the two simultaneous equations

\[
 C_{d(v)} B_w = B_v C_{d(w)},\qquad K(d(v),d(w))=K(v,w).
\]

The [product theorem](../work-intrinsic-product-cycle/CycleReturn.lean#L49) forces \(d(v)=iv\), where \(i^\dagger=-i\) and \(i^2=-1\). It also proves the converse. The signed hyperbolic comparison is then preserved too. The test is equivalent to having an operator \(J\) with \(J^2=-I\) commuting with every boost generator. Linearity of the unknown functions is derived. The [signed chart bridge](../work-intrinsic-product-cycle/CycleChart.lean) identifies the actual compact and reciprocal hyperbolic tables, including the zero-denominator convention.

## What is being counted

A direction is a scalar \(e\) satisfying \(e\bar e=1\). For weights fixed by conjugation, let \(L(f)=\sum_e w_e f(e)\). The [angular equation](SixAngular.lean#L13) integrates a single phase variable in a product of cubics. For every \(A,B,u,v\) it requires

\[
 L\big((A+\bar e u)^3(B+e v)^3\big)
 =4\big(A^3B^3+9A^2B^2uv+9ABu^2v^2+u^3v^3\big).
\]

Four is the mass convention of the existing design. Dividing by four gives the probability convention. The theorem counts directions in this sum. The full affine cubature combines several such sums.

1. [Extraction](SixAngular.lean) gives total mass four and vanishing moments in degrees one, two and three from the cubic equation alone. The [three-node obstruction](SixLower.lean) evaluates the monic cubic vanishing on the proposed nodes. Its nonzero constant term contradicts the moments. Padding with zero weights also excludes shorter rules.
2. On four unit nodes the [vanishing quartic](SixFour.lean) has all three middle coefficients zero. Multiplying by successive conjugate powers and summing recovers these coefficients. Thus every node has the same fourth power. At least two squares differ, since the second moment vanishes. Their ratio of directions squares to \(-1\).
3. [Support](SixRigid.lean) and [weights](SixUniform.lean) force exactly \(a,ia,-a,-ia\) with weights \(1,1,1,1\). Neither the cyclic order nor distinctness was supplied. Choosing \(a=1\) gives a multiplication cycle. The [converse](SixAngular.lean) verifies the four-node rule using a square root of \(-1\).
4. [Selection](SixSelection.lean) proves that existence of a four-direction rule, a compatible change of generators, orthogonality of a pair of reversed outputs, and the earlier phase datum are equivalent in these field models. The constructed complexification passes. Its real base fails.

## Why positive reproduction alone does not suffice

The [twisted field](SixTwist.lean) supplies \(t^\dagger=t,\ t^2=2,\ j^\dagger=-j,\ j^2=-t\), and proves that no element squares to \(-1\). Put \(b=2(t-1)\), \(z=(b-1)+bj\). The six nodes are \(\pm1,\ \pm z,\ \pm\bar z\). The [weight calculation](SixWeights.lean) constructs \(r,s\) with

\[
 N(r)=3((1-t)^2+5)/16,\qquad
 N(s)=t(1+t)^2/16,\qquad N(y)=y\bar y.
\]

Each of the first two nodes carries weight \(N(r)\). Each of the remaining four carries \(N(s)\). Antipodal pairing cancels odd moments. The identity \(N(r)+N(s)(z^2+\bar z^2)=0\) cancels the second moment. The norm weights have the [positivity meaning used by the project](../work-intrinsic-design/DesignChart.lean), finite combinations of evaluations closed under addition and norm scaling. This argument uses no ordering or analytic completeness of the field.

[Moments](SixMoments.lean) handles degrees one through three. [Nodes](SixNodes.lean), [values](SixValues.lean), [the measure](SixMeasure.lean) and [the affine transfer](SixMove.lean) adapt the earlier finite design and its reflection. They prove
\[
 A_z\!\left(k(x,\mathrm{up}(z))\,k(\mathrm{up}(z),y)\right)=k(x,y)
\]
for arbitrary homogeneous endpoints, with all samples in the affine chart. The compact label itself is also recovered. Here \(k\) is the positive Hermitian form cubed.

[The joint counterexample](SixCounter.lean) establishes WholeComparison, ReturnsAt, both signed Partners, full positive reproduction, a nonzero mixed map, and \(C_vC_w=-B_vB_w\) on one and the same model. It excludes central quarter-turns, orthogonal reversed outputs, the compatible change, PhaseDatum in every frame, and the earlier motion reports. This refutes an implication from that list of positive properties. It does not refute a stronger full datum that entails the missing condition. The construction does not decide whether a five-node rule exists in this field.

## Scope and checks

The generic results use [the existing field interface](../work-field-witness/ClaudeField.lean). The counterexample and the comparison of constructed models require no field hypothesis. The live selection question is whether the original reproduction rules force saturation of the four-direction bound or an equivalent condition. Analytic completeness, uniqueness of CH²/CP² and the thermodynamic unit remain separate obligations.

The [inventory](Declarations.md) lists 61 theorems and 13 explicit definitions in 17 modules. The [report](six-audit.json) includes generated declarations and dependencies. Lean 4.29.1 replayed 5,533 declarations including 3,938 proofs in an initially empty, trust-zero environment. No Mathlib, classification by families, or axiom constants occur in the proof archive. The independent checker tests proof memberships on both constructed tables and under WholeComparison. These checks register propositions with their hypotheses intact. Lean's kernel and type theory remain part of verification.

Use `python3 -B replay.py` for the detached archive check and a corrupted-proof control. Use `python3 -B check.py` in this directory for the clean source rebuild with neighboring suppliers. `AngularReproduction.zip` includes the local sources, checker, pins and compressed proof archive.
