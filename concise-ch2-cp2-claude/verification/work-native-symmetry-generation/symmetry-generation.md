# How the readings generate arithmetic

## One pair of points

Write \(Q\) for projective incidence, \(e\) for the first mark and \(o\)
for the origin. Operations in this note abbreviate relations between
points. The symbols in the calculation give a way to read the diagram.

For the compact form \(H(x,y)=1+\langle x,y\rangle\), make two products

\[
 d=H(x,x)H(y,y),\qquad c=H(x,y)H(y,x).
\]

When \(d\) is nonzero, find a dilation taking \(d\) to \(c\).
Call its value at \(e\) the spread \(t\). Find the quadrance \(q\)
by the translation test \(t+q=e\). This is the convention of this
development. At the origin and first mark the four form values are
\(1,2,1,1\), so the dilation sends \(2\) to \(1\). Its value \(h\)
at \(1\) satisfies \(h+h=1\). Both readings give that same point.
See [the unique half](../work-native-direction-recovery/NativeDirectionHalf.lean).

[Measure](NativeGenerationMeasure.lean) performs this construction with
the incidence pairing, translations and dilations. The reverse pair
supplies the second crossed factor. The proof of agreement with the
earlier metric uses the derived Hermitian law and inverse law to justify
the proportion in both directions. It also works for the other sign,
\(H(x,y)=1-\langle x,y\rangle\), with the nonzero denominator condition.
The compact reading is the one used as a total arithmetic input. On
the negative side the unit itself is a boundary point.

## The two directions of recovery

1. **Incidence to measurements.** The initial objects are points,
   incidence and two marks. Addition is tested by translations and
   multiplication by whether a dilation sends \(e\) to \(a\) and \(b\)
   to \(c\). These relational tests let us draw the proportion above
   before proving that it has the usual scalar interpretation.
2. **One measurement to arithmetic.** Take one complete compact table
   \(A\), with labels on the point carrier. Look for a label that occurs
   somewhere and is missing from a whole row. The pairs with such a
   label recover incidence. The non-origin mark picked out by a diagonal
   or missing label recovers the unit. This works even without a tag
   specifying which reading was supplied. See [the decoder](../work-native-intrinsic-limits/NativeFlowChannel.lean).
3. **Arithmetic on the recovered points.** Reapply the translation and
   dilation tests to that incidence and unit. Subtraction reverses an
   addition. The inverse is the factor giving the unit. Counting uses
   the intersection, expressed by quantifying over predicates, of all
   classes containing the origin and closed under adding the unit.
   Powers use such exponents. The bit points satisfy \(x^2=x\), with
   conjunction \(xy\) and disjunction \(x+y-xy\). See
   [the six operation graphs](../work-native-intrinsic-limits/NativeFlowArithmetic.lean)
   and [the computation laws](../work-native-direction-recovery/NativeDirectionArithmetic.lean).
4. **Arithmetic back to the signed table.** For a signed input \(K\),
   [ReadQ and ReadS](NativeGenerationState.lean) extract the unit from
   constant rows and use the relation recovered by the pole test. Either
   reading regenerates both signed kernels. The pole test identifies
   which one agrees at every entry with \(K\).

The dependency direction matters. A proof of a property of the recovered
operation can use the earlier derivation from incidence. No operation
table is given as an independent scalar input. Lean supplies equality,
quantification and its proof rules throughout.

## Joint conditions on the geometry

[Planar](NativeGenerationPlane.lean) retains the following tests. They
are checked together. We have no proof that an arbitrary invariant
relation satisfies them.

| Test | What is required |
| --- | --- |
| [Frame](NativeGenerationFrameAxis.lean) | Origin, perpendicular witness, projection, grid coverage, detection at the two axes, axial row separation, one-way reversal on the first axis, and an axis exchange fixing the diagonal |
| [Slides and Four](NativeGenerationShiftCore.lean) | Motions along parallel classes and four nonzero probes with crossing and separation properties |
| [ColumnMaps](NativeGenerationDilationColumn.lean) | For each nonzero axial target a total relation moving the unit there, fixing an origin and preserving the indicated column and second-mark comparisons forward |
| [Anchor and Transpose](NativeGenerationTranspose.lean) | Contact with the additive opposite of the unit, and a permutation fixing both marks that exchanges the arguments of every dilated incidence test |
| [Thin](../work-native-direction-recovery/NativeDirectionPanel.lean) | Identical rows rule out a proof of distinctness |
| [Sweep](../work-native-direction-recovery/NativeDirectionIncidence.lean) | Each point in the unit column can be moved onto the first line by an incidence correspondence |

The proofs construct reversible shifts, the required dilations and the
mirror test, and extend motion from the unit column. The result is
equivalent to the previous plane criterion. Existence of the listed
motions and the other tests remains a substantive geometric restriction.

## The complete table carries more than its group

A rescaling by an injective change of labels preserves the comparisons
used by a label-preserving motion. Recovering the actual table also
requires a condition on labels. [State](NativeGenerationState.lean)
asks for some marks and sign with the plane tests and
[Calibration](NativeGenerationCalibration.lean). Two pairs sharing a
dilated contact must have the same labels. Pairs with no such contact
also agree with one another. The remaining tests are on a single line.

In the signed form coordinate, read the label directly for the compact
sign. For the reciprocal sign undo inversion away from zero and leave
zero fixed. Require radial labels on the line. The resulting graph \(F\)
is total on the line, takes the unit to the unit and responds to each
dilation by a dilation. Its central second difference

\[
 B(x,y)=F(x+y)+F(x-y)-F(x)-F(x)
\]

must act by a dilation in \(x\) for each increment \(y\), with
\(B(1,1)\ne0\). [Curve](NativeGenerationShape.lean) specifies these
tests without a degree. They force a single-valued multiplicative response.
Rescaling gives \(B(ax,ay)=F(a)B(x,y)\).
[Polarization](NativeGenerationPolar.lean) in both orders gives
\(B(1,2x)=xB(x,2)\). Applying linearity twice more gives

\[
 F(x)B(1,2)=B(x,2x)=x^3 B(1,2).
\]

The [nonzero factor and cancellation](NativeGenerationRescale.lean)
give \(F(x)=x^3\). The [converse](NativeGenerationCubic.lean) verifies
the same tests on the cubic graph. Thus the cubic is forced under
these response conditions. Their necessity from bare symmetry alone
is open. The 58-declaration measurement replay excludes inversion and
conjugation. The separate 107-declaration table replay includes the
geometric inverse for reading reciprocal labels and excludes the cube
and the signed kernel.

## From a reading to a selected motion

After decoding origin and unit, find \(v,j\) such that \(v\) is in
contact with \(e\), and the five entries at
\((o,e),(o,v),(o,j),(j,e),(j,v)\) have the same value. The
[equator theorem](NativeGenerationEquator.lean) derives the line
condition on \(j\) as well as the turning test. Given one witness,
[candidates](NativeGenerationCalibration.lean) proves there are exactly
two opposite choices, the same for both readings. They are the two
possible images of the unit under selected motions. This characterizes
the choices without supplying a preferred orientation.

## Return to solution membership

[Verified](NativeGenerationCriteria.lean) still asks for a successful
equator test, [coverage of incident axial pairs](../work-native-projective-basis/NativeBasisCriteria.lean)
and [selected sequence limits](../work-native-projective-basis/NativeBasisControl.lean).
Either of the two derived readings suffices for the equator test.
These hypotheses enter the comparison with the supported solution.
They are absent from the direct arithmetic theorem.

[GenerationReport](NativeGenerationReport.lean) carries the implications
back through the accepted levels. It retains the sweep antecedent where
needed. [supported_generation](NativeGenerationSolution.lean) proves
the comparison in both directions and recovers the earlier inputs from
the first supported run. [Verified.solution](NativeGenerationDual.lean)
then returns the supported predicate for the contact relation decoded
from either reading. The uniqueness in this argument concerns inhabited
supported predicates for the specified initial table.

There is still a gap between the primitive reproduction requirement
and these joint hypotheses. Neither an unconditional model nor unique
selection of the full complex compact dual follows from this comparison.
Returning proofs inside the supported predicate also leaves Lean's
ambient reasoning rules in use.
