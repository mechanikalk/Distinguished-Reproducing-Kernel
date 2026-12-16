# How much arithmetic does the geometry give?

Start with a relation \(Q(x,y)\) on points. Scalar labels are points on a marked line. A table \(K(x,y,z)\) records that the comparison at \(x,y\) has label \(z\). A symmetry acts simultaneously on the two inputs, keeping each corresponding label fixed. This distinguishes the table from its symmetry group.

## Reading a line

A point is an origin when its row is empty. A point \(x\) is radial to \(e\) when they coincide or have no common neighbour. Write \(x\sim_k y\) when their comparisons agree at every point radial to \(k\). A parallel correspondence is total and onto and preserves and reflects each such equivalence for a nonorigin mark. A slide along \(f\) also carries every point to one in its own \(\sim_f\) class.

The [local criterion](NativePencilOrbitLocal.lean) has the following inputs.

1. There is a unique origin \(o\), and the first mark \(e\) satisfies \(\neg\mathrm{Origin}(e)\).
2. The first line consists exactly of the points \(x\sim_f o\). Its nonorigin points determine that same radial line. Incidences out of this line reverse.
3. An incidence correspondence exchanges \(e,f\) and fixes the diagonal through a corner. Every point can be carried to the first line by an incidence correspondence whose chosen fibre excludes provably distinct preimages.
4. One slide takes \(o\) to \(e\). For every \(x\), either \(o\sim_e x\) or a parallel correspondence fixing \(o\) takes \(e\) to some \(a\sim_e x\).

The final condition makes a constructive alternative explicit. A negated origin predicate does not in general supply a chosen edge. The proof also distinguishes equality of rows from equality of points. [Pinning](NativePencilOrbitPin.lean) gives equality on the axis and double-negated equality for general points with the same row.

Conjugating the one slide by an origin-fixing motion moves the origin to a representative of any nonsilent first reading. Reversing that slide centers the reading. Exchange and transport give [slides in all directions](NativePencilOrbitMotion.lean). The [two axes](NativePencilOrbitAxes.lean), [four directions](NativePencilOrbitFour.lean) and [projection theorem](NativePencilOrbitGrid.lean) follow jointly. This supplies the incidence and motion data used below.

## Multiplication before a mirror

Use a grid point with readings \(a,b\) and compare it in the corner direction to read \(a+b\). For the product \(ax=t\), draw \((e,x)\) and require \((a,t)\) to lie on its ray. The notation describes grid predicates on points.

Projection at \(a\) gives a unique \(t\). Exchanging the coordinates turns the problem of finding \(a\) for fixed \(t\) and nonzero \(x\) into another projection. [Right division](NativePencilOrbitCancel.lean) also allows \(t=0\). For the other order of division, take an origin-fixing parallel correspondence sending \(e\) to \(a\). Its restriction to the line acts by left multiplication by \(a\). Its reverse therefore gives the inverse. In detail, if it sends \(b\) to \(e\), it gives \(ab=e\). Its reverse sends \(e\) to \(b\) and \(a\) to \(e\), giving \(ba=e\).

Composition gives associativity. Preservation of sums gives [left distributivity](NativePencilOrbitGroup.lean). For [right distributivity](NativePencilOrbitDistribute.lean), both product points on a common ray are silent for a perpendicular probe. Their sum is silent there too, which determines its height. Comparing row sums with column sums through one corner gives [additive associativity](NativePencilOrbitAddition.lean).

There is also a useful [obstruction to doubling to zero](NativePencilOrbitDiagonalSum.lean). Exchange makes \(e,f\) indistinguishable at the corner probe \(k\). If \(e+e=o\), then \(k=e+f\) is silent at its own probe. Transport to the first line contradicts the separation there. An origin-fixing parallel motion pulls any nonzero self-opposite point back to the unit.

[Spine.ring](NativePencilOrbitRing.lean) assembles the laws as predicates on the radial carrier. This yields a division ring with \(1+1\ne0\). Multiplicative commutativity and characteristic zero require further argument. The [dependency audit](check_boundary.py) excludes the mirror, anchor, table and metric construction from this proof.

## From the motion tests to the two readings

[Drawing](NativePencilOrbitMarks.lean) makes the slide carry a predecessor of the origin to the origin, with that predecessor incident to the unit. [Step](NativePencilOrbitStep.lean) proves that the predecessor represents \(-e\), so the slide also fixes the scale. For the compact input the corresponding incidence is derived below.

[Contact](NativePencilOrbitContact.lean) asks for one incidence relabelling \(r\) fixing the two marks. For each nonzero axial \(x\), some origin-fixing parallel correspondence must carry \(e\) to \(a\) and \(r(x)\) to \(v\) with \(Q(a,x)\) and \(Q(e,v)\). Its action gives \(a\,r(x)=v=-e\). The incident point on the first line is unique, as is the solution of this product equation by right division. Hence for every axial \(w\)

\[
Q(w,x)\ \longleftrightarrow\ w\,r(x)=-e .
\]

[The mirror proof](NativePencilOrbitMirror.lean) handles the zero case separately and recovers the full transposition test. This still requires a common relabelling for all the local matches. The equivalence with the earlier plane test also proves necessity.

In the [area construction](../work-native-projective-area/projective-area.md), let \(u,v\) denote the two diagonal entries of the compact form, and \(a,b\) the off-diagonal entries. With \(D=uv\), the two measured areas determine

\[
qD=uv-ab,\qquad sD=ab .
\]

Here \(q\) is quadrance and \(s\) is point–line spread. In this convention \(q+s=1\). The [recovery theorem](NativePencilOrbitReturn.lean) proves that \(Q(x,x)\) is impossible and that the compact measurements exist uniquely at every pair. On the negative side one must retain the nonzero-denominator restriction for normalized areas.

Each of the two compact measurement graphs independently decodes addition, subtraction, multiplication, inversion off zero, powers at internally marked exponents, AND and OR on idempotents. The determinant diagrams use the earlier incidence constructions of sum and product. Their agreement with the measurement decoder checks recovery from either graph. The independent division ring proof explains why this route avoids taking arithmetic on an external scalar field for granted.

## Returning to the table

For a proposed compact table [CompactData](NativePencilOrbitData.lean) uses \(Q(x,y)\) precisely when some output at \(x,y\) indexes a constant row. It tests axial conditions and a slide, transports preserving every label for the exchange and orbit tests, the contact condition, and the earlier [survey](../work-native-projective-area/NativeAreaTest.lean). A survey checks totality, reflection of opposite form values into opposite labels, and a regular area observation for each pair of opposite nonzero form values.

The [compact normalization proof](NativePencilOrbitCompact.lean) needs only the origin row, the unit column and reflection in addition to the motion geometry. The origin row is constant by comparing its entries with a shared opposite form. The output where the unit column has zero form is self-opposite, hence the origin by the diagonal argument. The predecessor is therefore incident to the unit. Regular samples subsequently identify the remaining labels.

[Paired](NativePencilOrbitData.lean) tests a proposed reciprocal table against the other sign of the survey on the same geometry. The [partner theorem](NativePencilOrbitPair.lean) constructs one from the compact data alone, with uniqueness up to pointwise agreement for those marks. The two tables have the same action predicate. A pole distinguishes them. The [transpose obstruction](../work-native-projective-area/NativeAreaReturn.lean) also persists. Even identical incidence, actions and selected motions leave room to alter labels.

[OneSide](NativePencilOrbitState.lean) is equivalent to the inherited signed state criterion. [ClosedDrawing](NativePencilOrbitDual.lean) also requires coverage of axial contacts by realized sources and the settling of their comparisons. This gives the two opposite generator choices relative to a witnessing frame. [The attached report](NativePencilOrbitReport.lean) preserves the conditional arguments at the accepted levels. The reverse proof in [supported_pencilOrbit](NativePencilOrbitSolution.lean) reads the earlier three inputs from its level-zero report. Thus the return proves equivalence of criteria. It leaves open an independent construction of those premises, full carrier selection and any claim that the underlying logic derives itself.
