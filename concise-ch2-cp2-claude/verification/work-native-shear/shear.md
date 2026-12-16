# A projective construction of the comparison table

Write \(Q\) for incidence on a carrier \(X\), \(e,f\) for two marks and \(o\) for the origin. The full value relation is \(K(x,y,z)\). Equality of value relations here means agreement at every triple. The symmetry group preserving a table and the table itself play different roles. The construction tests actual values, including the unit label at a distinguished pair.

## 1. Generate a comparison

Start by putting label \(e\) on the pair \((e,f)\). Permit two operations on either column.

* Rescale the column and its label by the same radial dilation.
* Add a scaled copy of the other column and retain the label.

A relation closed under these rules and containing the starting label is a [StablePair](NativeShearBase.lean). A label is generated if every such relation contains it. This gives a least stable comparison. Its definition quantifies over relations. It requires no supplied determinant, field, or iteration counter.

The operations have geometric content. [ProjectiveScale](../work-native-frame-recovery/NativeFrameProjectivePair.lean) uses total radial relations preserving indistinguishability by each nonzero probe. [IntrinsicSum](../work-native-frame-recovery/NativeFrameTranslateProbe.lean) ranges over total ternary relations with origin as identity that respect the same probes in both arguments. These predicates specify how points may be combined. The proofs identify the resulting relations with arithmetic under the recovered geometry.

Assume the intermediate incidence geometry called `Spine`. Elimination gives a generated label for every pair ([generated_total](NativeShearReach.lean)). Now move one column, move the other, and undo the first move before undoing the second. Both columns return to the seed. If that seed admits only the unit label, the two orders of acting on the pivot must agree ([seed_commute](NativeShearCommute.lean)). Conversely, under commutation, oriented area is stable under all four operations. Total generation and single-valued area identify the least comparison with area. Thus [seed_iff and generated_iff](NativeShearSeed.lean) give

\[
\text{unique seed label}
\quad\Longleftrightarrow\quad
\text{commutation}
\quad\Longleftrightarrow\quad
\text{unique axial label at every pair}.
\]

## 2. Obtain the seed test from the returned table

[Replays](NativeShearFeedback.lean) combines the following requirements.

1. [MotionCore](../work-native-polar-return/NativePolarReturnMotion.lean) asks for an empty origin row, reversed incidences at pivot images, exchange of axes, rotations into the images with a double-negated fibre condition, and resolution of every point by the probes.
2. One slide along \(f\) takes \(o\) to \(e\).
3. For a radial \(a\), if \(K(a,e,o)\) and \(z\) labels the entire origin row, then \(Q(a,z)\). Here \(K\) is the generated recording below.

To record \((x,y)\), deflect each mark \(w\) using the label \(a\) for which \((w,y)\) and \((a,e)\) have the same dilation probes. Add the corresponding scaled \(x\) to \(w\). Require a common scale that reproduces the deflection at the first point of *every* pair with the probes of \((x,y)\). Apply that scale to both deflected marks and read the generated comparison. In the recovered coordinates, writing \(P\) for the pairing, [follow_form and relay_iff](NativeShearFollow.lean) identify the scale and the action as

\[
h=1+P(x,y), \qquad w\longmapsto h\bigl(w+P(w,y)x\bigr).
\]

[Replays.active](NativeShearLive.lean) excludes the silent pivot using feedback. This allows recovery of the spine. Every seed label then occurs constantly along the origin row. At the opposite pivot the two transformed columns collapse to the origin and produce the zero label. Applying the same feedback test to every seed label forces both the normalization and seed uniqueness ([pin_seed](NativeShearPin.lean)). This is where the constraints act together.

[replays_iff](NativeShearMatch.lean) proves equivalence with the previous marked criterion `Start`. The table is the compact signed volume, with value \(h^3\). It also agrees with the earlier two-label walk. The direct proof of [local_bootstrap](NativeShearClosure.lean) uses neither that walk nor its mask.

## 3. Read measurements and arithmetic

In the derived coordinates write \([u,v]\) for the generated label of two columns. The [scalar constructions](NativeShearArithmetic.lean) give

\[
xy=[(x,0),(0,y)],\qquad
x+y=[(x,y),(-1,1)],\qquad
x-y=[(x,y),(1,1)].
\]

A multiplicative inverse is a rectangle whose label is one. The power graph is the least relation starting with \((0,1)\) and closed under the simultaneous steps of adding one to the exponent and multiplying by the base. The exponent ranges over generated steps. On multiplicatively idempotent inputs the two logic operations read \(xy\) and \(x+y-xy\). The construction makes no claim of exponentiation at arbitrary field exponents or of bitwise operations on arbitrary integers.

For each sign write \(H\) for the scale just recovered or its half-turn variant. Put \(u=H(x,x), v=H(y,y), a=H(x,y), b=H(y,x)\). [ColumnRead](NativeShearMetric.lean) uses the same comparison to enforce

\[
d=uv\ne0,\quad
d q=[(u,a),(b,v)]=uv-ab,\quad
d t=ab.
\]

Here \(q\) and \(t\) are the project's quadrance and spread. No division is performed at a zero denominator. Compact readings exist uniquely at every pair. For the other sign the domain is exactly `FreePair`, excluding self-contact with a half-turn at either endpoint. The partner **table** uses the extended reciprocal sending a pole to zero. That convention does not supply an inverse at zero.

[ColumnRecovery](NativeShearReading.lean) works from one complete compact projection on the same carrier. It recovers the incidence, pivot, both tables, both signed readings on their domains, the seven arithmetic relations and the return graph. The decoder does not need a tag saying which projection it was given. [ColumnSteps](NativeShearIteration.lean) allows a different choice of marks at each step. Each recovered incidence is pointwise equivalent to the original, and the original marked table remains reconstructible. This is a closure statement for the specified operations.

## 4. Does reproducing the incidence table determine every value?

For the least stable comparison, feedback suffices under the stated motion conditions. To test whether another stable relation could give the same incidence but different values, [Reconstructs](NativeShearState.lean) ranges over **any** stable comparison and reads its axial outputs. It adds a local exclusion to the feedback test. If the cell \((a,e)\) has the origin label and \(z\) labels the entire origin row, that cell must exclude \(z\).

The seed argument and [backward propagation](NativeShearBack.lean) control the nonzero cases. At the collapsed pair an extra nonzero axial label could be rescaled to the unit, contradicting the exclusion ([ReturnsPair.zero](NativeShearCollapse.lean)). [independent_pair](NativeShearExact.lean) identifies the measured tables of any two admitted comparisons. [Reconstructs.unique](NativeShearDirect.lean) permits a change of transverse mark at fixed incidence and pivot. These results concern the measured outputs. They do not assert equality of all possible auxiliary relations.

To see the need for care, [Padded](NativeShearPadded.lean) allows every label at the pair of zero columns. The stable rules still hold. [padded_constant and padded_edges](NativeShearEdges.lean) prove that constant rows and recovered incidence are unchanged. Yet the collapsed cell has surplus labels. [missing_condition](NativeShearClosure.lean) gives this construction for every marked input satisfying `Replays`. This example concerns potentially multivalued relations. It cannot be used to infer failure of uniqueness among single-valued tables.

## 5. What enters the supported solution?

[ShearReport](NativeShearReport.lean) contains the earlier report, reconstruction, its independence and limitations, and agreement with the walk. [supported_shear](NativeShearSolution.lean) attaches these propositions at every accepted level. The extended book agrees pointwise with its predecessor and the support criterion remains equivalent to `Three`. The implications retain their premises. In particular the supported route still uses the earlier input evidence. The lifted drawing uses `Cover` and `Settled`, and the closed table characterization includes `Sweep`.

The next foundational question is whether exact reproduction of a more primitive relational structure forces the motion, slide, feedback and choice of local response rules together. Existence and uniqueness across carriers, the complete complex realization and a derivation of the reasoning rules themselves remain open.
