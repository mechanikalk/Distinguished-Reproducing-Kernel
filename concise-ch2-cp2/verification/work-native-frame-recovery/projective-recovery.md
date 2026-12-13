# What the whole table determines

Suppose a state has point-valued comparisons \(K(x,y)\). A motion
changes both input sites and preserves their comparison value. Write the
invariance requirement as

\[
 \mathcal K(\Sigma)=K,\qquad T_K(\Sigma)=(K,\Sigma'),\qquad
 \mathcal K(\Sigma')=K .
\]

There are two questions here. Which motions preserve a given table?
Which tables have enough structure to reconstruct a geometry? The results
below answer the first for the realized compact cubic and give a conditional
reconstruction for the second.

## From one table to one distinguished value

Lean represents outputs by graphs. For the compact cubic the graph has
the interpretation \(K(x,y)=(1+H(x,y))^3\), with \(H\) linear in its
first argument. The input to the decoder is just the ternary relation
\(K(x,y,z)\). Define

\[
 C(x,z)\iff \forall y\,K(x,y,z),\qquad
 Q(x,y)\iff \exists z,w\,\bigl(K(x,y,z)\land C(z,w)\bigr).
\]

On a realized table \(C(x,z)\) holds exactly when \(x\) is the origin
and \(z\) is the scalar unit \(e\). The common output names the unit.
The recovered relation is incidence, equivalently \(H(x,y)=-1\).
These assertions use the joint geometric conditions in the
[constant row proof](../work-native-code-recovery/NativeCodeKernel.lean).

An input site can move even if its name is fixed as an output.
[unit_not_invariant](NativeFrameProjective.lean) shows that a predicate
on sites containing \(e\) and invariant under every pairing action
contains points in at least two different incidence rows. Treating
the unit as the common output avoids a requirement to single out an
input site invariant under all motions.

## Arithmetic from incidence

The following definitions can be read without coordinates. A point with
no incident partner is an origin. The ray of \(k\) consists of \(k\)
and every point having no common incident partner with \(k\).
Write \(x\sim_k y\) when \(x\) and \(y\) have the same incidence
answers against every point on that ray.

**Addition.** Consider every total ternary relation with the origin as
a two-sided neutral element that respects each \(\sim_k\) for non-origin
\(k\). More explicitly, if the two pairs of inputs agree respectively
under \(\sim_k\), all their allowed outputs must agree under \(\sim_k\).
A point is an allowed sum if some such relation produces it.
[IntrinsicSum](NativeFrameTranslateProbe.lean) proves that the incidence
tests force a single output row under the geometric conditions. Restrict
all three arguments to the ray of \(e\) to get scalar addition.

**Multiplication.** A dilation is a total relation \(D\) sending each
site to its own ray and preserving all the same probe comparisons.
On the scalar ray, define

\[
 x y=z \iff \exists D\quad D(e,x)\land D(y,z)
 \quad\text{with }D\text{ a dilation}.
\]

The proof that this works uses a second direction to check the
construction. In a compatible grid the probes at \((1,1)\) force the
image of \((0,1)\) to be \((0,x)\). The probes at \((1,\bar y)\)
then force the image of \((y,0)\) on the scalar line to be \((xy,0)\).
Conversely, the proof constructs a dilation for every scalar.
See [Dilation.product](NativeFrameDilation.lean) and
[the full scaling relation](NativeFrameProjectivePair.lean).

**Other operations.** Subtraction solves an addition equation. The
inverse graph solves \(xy=e\). It has a unique two-sided output precisely
on the nonzero scalars and undoes multiplication. Natural powers iterate
the recovered product. Bit values are the multiplicative idempotents,
proved to be exactly the origin and the unit. Conjunction is the product
on bits, disjunction is \(x+y-xy\), and complement is \(1-x\).
[Projective.Arithmetic](NativeFrameRing.lean) includes all eight binary
truth-table entries. The signed reciprocal kernel separately uses a
totalized reciprocal at zero. That convention never enters division
in the measurement graph.

## From projective comparisons to quadrance and spread

For each scalar \(s\), let \(v\) run over the row of the dilation of
\(y\) by \(s\). A scalar \(r\) is the recovered pairing when

\[
 \forall s,v\quad v\in s y \ \Longrightarrow\
 \bigl(Q(r,s)\ \longleftrightarrow\ Q(x,v)\bigr).
\]

[projective_pairing](NativeFrameProjectivePair.lean) proves existence and
agreement with \(H(x,y)\) via the radial tests and uniqueness of the
scalar row representative. The star graph similarly asks which scalar
turns incidence against every scalar probe into a product of \(-1\).

Use the recovered operations to form \(A_\pm(x,y)=1\pm H(x,y)\).
On the domain \(A_\pm(x,x)A_\pm(y,y)\ne 0\), the paper's normalized
comparison convention is

\[
 t_\pm(x,y)=\frac{A_\pm(x,y)\overline{A_\pm(x,y)}}
                   {A_\pm(x,x)A_\pm(y,y)},\qquad
 q_\pm(x,y)=1-t_\pm(x,y).
\]

Here \(t\) is the spread reading and \(q\) the quadrance reading.
For example, in an ordinary orthonormal two-coordinate chart take
\(x=(1,0)\) and \(y=(0,1)\). The plus form gives numerator \(1\)
and denominator \(4\), hence spread \(1/4\) and quadrance \(3/4\).
The minus form has a zero denominator at these sites and produces no
reading there. This example illustrates the formulas. The general Lean
proof uses the incidence relations.

[Projective.measurements](NativeFrameMetric.lean) proves symmetry,
realness, normalization and uniqueness on each domain. A diagonal
compact reading is \((0,1)\). Checking whether the spread of a pair
equals the quadrance of a diagonal recovers incidence exactly when
all those diagonal readings exist. Under the joint conditions, exact
return through this test is equivalent to all three conclusions together

* \(H(x,x)=0\) exactly at the origin.
* The compact comparison is defined for every pair.
* Zero compact quadrance detects equality of incidence rows.

The theorem uses row equality. Replacing that conclusion by literal
equality of representatives requires a further justification.

## Recovering symmetry without taking a cube root

For \(r=H(x,y)\), read the cubic table at \((x,y),(-x,y),(2x,y)\).
The corresponding values are

\[
 (1+r)^3,\quad (1-r)^3,\quad (1+2r)^3 .
\]

[Interpolation](NativeFrameInterpolation.lean) proves that two candidate
scalars giving the same triple coincide. The argument compares
complementary inputs at sums 2 and 3. Any incidence correspondence
covering both sides transports the inverse and double on rows.
Consequently, [RealizesKernel.symmetry](NativeFrameExtract.lean) proves
that preserving the cubic at every pair is equivalent to preserving
the pairing at every pair. Neither input unit needs to stay fixed.

Among all comparison-preserving actions on rows, require that the
motion commute with every such action and have exact order four.
[RealizesKernel.phases](NativeFrameExtract.lean) gives precisely the
two inverse scalar phases. Centrality and period are additional
selection tests. [Conjugation](NativeFrameAnti.lean) preserves the
two metric tables but changes the cubic, so metric symmetry alone
cannot replace exact label preservation.

## What closes and what remains

Once a compatible frame exists, a candidate second direction yields
the same arithmetic and readings as soon as both incidence diagrams
\(0+1=1\) and \(1+0=1\) succeed. The old diagrams depend on that
candidate, which makes these genuine tests. To restore the entire
joint hypothesis for the new frame one also needs a reversing
incidence permutation fixing the two units. The direct construction
of arithmetic above needs no second direction as an argument.

[return_frames](NativeFrameSolution.lean) folds these proofs into the
supported interpretation at every certificate depth. It is an
equivalence with a certification condition that includes geometric
evidence. Deriving that evidence from a weaker simultaneous constraint
on the state remains open. In particular, the theorem does not infer
a unique nonempty universe from invariance alone. The [audit](README.md)
separates the dependencies of the definitions, the geometric proofs
and the full certificate construction.
