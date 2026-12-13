# Arithmetic from quadrance and directional spread

The [entry point](NativeRayBook.lean) extends the [compact measurement results](../work-native-norm-comparison/README.md). Two constructions of arithmetic agree on every pair of self-adjoint inputs. One reads shifts and scales on the unit axis. The other combines quadrances by perpendicular sums and common scaling, then uses displacements between those readings to represent signed values.

## What is measured

Write \(H(u,v)\) for the pairing recovered by [incidence tests on dilations](../work-native-frame-recovery/NativeFrameProjectivePair.lean#L15) and \(N(u)=H(u,u)\). In the recovered affine chart let \(u\) be a displacement from \(x\) to \(y\). The [side quadrance](NativeRaySide.lean#L18) is \(Q_{xy}=N(u)\). All representatives give the same answer. Reversing the side preserves it, and its vanishing means equality of the comparison rows.

For two live directions \(u,v\), [RayReading](NativeRayBase.lean) gives a spread \(s\) and an overlap \(t\) by the equations

\[
t\,N(u)N(v)=H(u,v)H(v,u),\qquad t+s=1.
\]

Their denominator is required to be nonzero. Both values are unique. The [change of representative](NativeRayChange.lean) and symmetry proofs allow either live ray representative to move. The spread vanishes [exactly for alignment](NativeRaySide.lean#L32) and equals the unit [exactly for perpendicularity](NativeRayValue.lean). For a [vertex reading](NativeRayVertex.lean) use the two outgoing displacements. Both endpoints must have rows distinct from the vertex row.

For a triangle \(x,y,z\) let \(s_x\) and \(s_y\) be its spreads at \(x\) and \(y\). Lean proves the [spread law](NativeRayLaw.lean#L58) and [Pythagoras](NativeRayRight.lean#L25)

\[
s_x Q_{xz}=s_y Q_{yz},\qquad
s_x=1\ \Longrightarrow\ Q_{xy}+Q_{xz}=Q_{yz}.
\]

The [Gram determinant](NativeRayShear.lean) is unchanged on replacing the second vector by its sum with the first. Cancelling the nonzero quadrance of the common side yields the spread law even when both spreads vanish. These results concern the Hermitian affine chart. Intrinsic geodesic triangles in the full curved spaces would require their own angle and side laws.

## How the measurements generate scalars

The compact two-point graph of the previous stage uses a normalized quadrance \(q\) and a complementary reading. The [range theorem](NativeRayBridge.lean) shows that the pairs measured from the origin are precisely the directional pairs \((s,t)\) from the unit direction for which \(t\ne0\). In this correspondence \(q=s\). The perpendicular endpoint \((1,0)\) is available to directions. It has [no finite ratio](NativeRayDraw.lean#L23).

For each pair solve \(nt=s\). As the pair varies, [the resulting values](NativeRayDraw.lean) are exactly the side quadrances and exactly the represented squared norms. An explicit [construction](NativeRayImage.lean) takes a unit vector \(e\) and a perpendicular \(w\) with \(N(w)=n\). The directions \(e,e+w\) have overlap and spread satisfying \(t(1+n)=1\) and \(nt=s\). The [scaled product](NativeRayJoint.lean#L15) also recognizes this ratio through a geometric comparison.

[Two constructions](NativeRayConstruct.lean) handle these quadrances, including zero. For \(a=N(u)\) and \(b=N(v)\) choose perpendicular representatives. The quadrance of their sum is \(a+b\). For a product, use a scale parameter \(k\) with \(N(ke)=a\). Applying the same parameter to a vector of quadrance \(b\) gives one of quadrance \(ab\). The two scale witnesses need only agree on the parameter. Both tests have proved converses.

A [signed reading](NativeRaySigned.lean#L15) is a displacement on the axis from one quadrance to another. Every self-adjoint scalar occurs. With \(x=b-a\) and \(y=d-c\), draw the following pairs of endpoints

| Reading | First endpoint | Second endpoint |
| --- | --- | --- |
| \(x+y\) | \(a+c\) | \(b+d\) |
| \(xy\) | \(ad+bc\) | \(ac+bd\) |

The [addition](NativeRaySigned.lean#L66) and [multiplication](NativeRaySigned.lean#L88) equivalences hold for every representation. The [table agreement proof](NativeRayJoint.lean#L42) connects both constructions to the [earlier closure theorem](../work-native-norm-comparison/NativeNormClosed.lean#L37). This includes subtraction, marked powers, unique two-sided reciprocals away from zero and conjunction and disjunction on bits. With a phase, pairs of signed readings give the [scalar coordinates and formulas](../work-native-norm-comparison/NativeNormCompose.lean).

## Scope of the proofs

The signed definitions use incidence, translations, pairing and dilations. The [translation test](../work-native-frame-recovery/NativeFrameTranslateProbe.lean#L146) quantifies over total relations with a two-sided origin that preserve all nonzero probe comparisons. The [dilation test](../work-native-frame-recovery/NativeFrameDilation.lean#L15) quantifies over total radial relations preserving the comparisons. These are constraints on admissible relations. Existence and agreement of the required readings are proved within the stated geometry. Their individual dependency sets in [boundary.json](boundary.json) have 28 and 29 declarations respectively. Neither includes the scalar operation graphs. The proofs of agreement use the previously derived arithmetic. The directional spread definition itself uses the projectively defined product and sum to state its two equations.

| Conclusion | Inputs to the proof |
| --- | --- |
| Pythagoras and side reversal | The recovered incidence structure called Spine |
| Spread law | Spine and commuting scalar products |
| Signed geometric sum | Spine and a normalization anchor |
| Signed geometric product | The same inputs plus commuting scalar products |
| All angle laws and agreement with a measurement table | [Joint plane and dilation tests](../work-native-intrinsic-tests/NativeIntrinsicTestPair.lean#L28) and either complete compact measurement graph |
| The geometry and arithmetic on the actual incidence | An [exact return](../work-native-total-comparison/NativeTotalCompare.lean#L38) and pointwise incidence agreement |

[WholeComparison.rays](NativeRayResults.lean#L53) supplies the results at every successful return and for every positive measurement graph. A full reply inherits them. [ray_membership](NativeRayBook.lean#L45) shows that adding the proofs at every accepted depth preserves membership in both directions. The [indexed realization](NativeRayBook.lean#L52) retains the earlier support conditions and asks for a sweep. The direct [return theorem](NativeRayResults.lean#L63) needs no additional polar-contact coverage or unique limit.

The exact return includes a prescribed trial and reconstruction of the whole table. Deriving that trial from bare symmetry and nonemptiness, proving selection of the full complex compact dual and discharging the remaining support conditions are [open problems](foundation-progress.json). Membership preservation alone supplies none of these implications.

## Verification

There are 20 mathematical modules and [73 named theorems](theorems.json). The [ownership audit](core-owners.json) reports no Lean axioms for all 102 declarations. No Mathlib or Drk module occurs in the audited imports. The [boundary check](check_boundary.py) identifies 68 direct proofs avoiding Nat and the listed coverage and separation conditions. Of these, 52 also avoid Bool, Int and List. The other five proofs attach and read the indexed report.

Each [kernel replay](kernel-replay.json) starts from an empty environment with zero imports and trust level zero. The ten measurement and construction definitions require 39 submitted declarations. The 68 direct proofs require 4,981 and the full 73 require 10,680. The kernel generates 8, 90 and 230 additional recursors respectively. The audited closures contain no axiom, opaque or quotient declarations. Lean's type formation and inference rules still check the terms.

With the preceding snapshots in place, run the following from this directory.

~~~sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B checkpoint.py --dry-run
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
~~~
