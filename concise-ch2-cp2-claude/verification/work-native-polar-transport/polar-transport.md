# What a single reading determines

Let \(K(x,y,z)\) say that the comparison of \(x,y\) has label \(z\). All three entries are points. Write \(Q=\operatorname{KernelEdges}(K)\). An edge occurs when the label of the comparison is itself the index of a constant row. We use \(o,e,f\) for the origin and the two marks. Equalities of tables in these results mean agreement for every \(x,y,z\).

## The assumptions and where each is used

| Lean input | What follows |
| --- | --- |
| [LocalSpine](../work-native-pencil-orbits/NativePencilOrbitLocal.lean) or equivalently Spine | Division ring laws on the first axis, a unique adjoint, the pairing and two-norm anisotropy |
| Spine and Anchor | Unique compact readings, no return of positive marks to zero, area operations and powers |
| Spine, Anchor and Consistent | Commutative multiplication, a mirror on flags and unique compact response table |
| [Datum](NativePolarTransportDatum.lean) | The previous conditions for the incidence of the table, recovery of both signs from either compact reading and regeneration of the tests |
| Partners plus Cover and Settled on flags | Closed drawings and the equivalence between generators and the supported solution there |

The first row requires a unique silent point, a live unit, the pencil and reversal conditions, an exchange, the orbit condition, one slide and the indicated action of the stabilizer. The [table formulation](NativePolarTransportDatum.lean) tests exchange and motion to the axis by correspondences preserving every label. The theorem `datum_local` proves equivalence to LocalSpine and Tests. Obtaining these conditions from primitive invariance is still open.

## Geometry first

The earlier checkpoint constructs addition by translations and multiplication by dilations, with products in a specified order. These are graphs on points. A [projection](NativePolarTransportProject.lean) now constructs \(x^*\) by taking the unique point of the first axis that agrees with \(f\) on the pencil indexed by \((1,x)\). The adjoint reverses products, preserves sums and squares to the identity. The projective pairing in two coordinates is
\[
  \langle(x,y),(c,d)\rangle=xc^*+yd^* .
\]
The [anisotropy argument](NativePolarTransportClean.lean) proves that \(xx^*+yy^*=0\) forces \(x=y=0\). A nonzero first coordinate would make the probes along its line silent, contradicting the existence of its own distinguishing probe. Exchanging the terms gives the second conclusion. This is an algebraic vanishing criterion. No order or analytic norm is assumed.

Anchor means that the additive opposite of the unit is incident with it. It rules out diagonal edges in this geometry. With \(H_\pm(x,y)=1\pm\langle x,y\rangle\), set
\[
 u=H_\pm(x,x),\quad v=H_\pm(y,y),\quad
 a=H_\pm(x,y),\quad b=H_\pm(y,x),\quad d=uv,\quad c=ab .
\]
The area of \((u,a),(b,v)\) is \(d-c\). The ordered equations for the project's quadrance \(q\) and spread \(t\) are
\[
 qd=d-c,\qquad td=c,\qquad t+q=1 .
\]
[Gram equivalence](NativePolarTransportGram.lean) and [the projective proportion](NativePolarTransportRead.lean) establish the same readings. The [metric proof](NativePolarTransportMetric.lean) provides existence and uniqueness everywhere for the compact sign and on the nonzero-denominator domain for the other sign. The name spread here follows the existing point-pair convention for the complementary ratio. A reading of either signed table uses its recovered **compact** geometry.

## Arithmetic back from a measurement

An attained label omitted from some row identifies the contact relation. Its behavior together with diagonal labels identifies the unit. [The decoder](NativePolarTransportDecode.lean) proves these facts for a complete quadrance table or a complete spread table on a common point carrier. It takes no tag saying which table was supplied.

For an ordered area \(D((a,b),(c,d))=ad-bc\), the [operation graphs](NativePolarTransportOperations.lean) are read as follows.

| Output | Input pair |
| --- | --- |
| \(xy\) | \((x,0),(0,y)\) |
| \(x-y\) | \((x,y),(1,1)\) |
| \(x+y\) | \((x,y),(-1,1)\) |
| Inverse of nonzero \(x\) | Find \(y\) whose product area with \(x\) is one |

The two-sided inverse and cancellation laws come from the [motion argument](../work-native-pencil-orbits/NativePencilOrbitGroup.lean). Repeated multiplication over marks produces [unique powers](NativePolarTransportOperationsPower.lean). The [no-return argument](NativePolarTransportOperationsFinite.lean) uses the centrality of the marks and a finite-sites contradiction. Exponents here range over the marks generated from zero by the unit step. The [bit proof](NativePolarTransportBits.lean) obtains exactly the two idempotents \(0,1\) and checks AND by \(xy\) and OR by \(x+y-xy\). These calculations concern values on the axis. The metalanguage still uses Lean propositions and inference.

## Why joint area consistency matters

[Tests](NativePolarTransportResponse.lean) requires a label at every entry, its agreement with the image area of the reference pair \(e,f\), and agreement for every input pair of unit area at entries \(((0,b),e)\). It uses the specified response
\[
 w\longmapsto H_+(x,y)\big(w+\langle w,y\rangle x\big).
\]
The response is a proposed geometric condition, expressed using projective operations. Its form and the choice of probes are inputs to this investigation. The origin row and the collapse at zero form [force Anchor](NativePolarTransportNormalize.lean) because the relation is read from the table itself.

At the transverse entries the response is the shear \((t,k)\mapsto(t,k+tb)\). Compare \((e,f)\) with \((e,(t,1))\). Each has area one. The outputs have areas \(1\) and \(1+tb-bt\), so agreement [forces commutation](NativePolarTransportShear.lean). The [converse](NativePolarTransportUniform.lean) proves the full unit-area response law. The compact table is the cube of \(H_+\). Its reciprocal partner is the inverse cube of \(H_-\) off its pole, with the inherited zero convention at the pole. The inverse law only claims division for nonzero inputs.

## What closes and what remains open

1. A [flag](NativePolarTransportTwin.lean) pairs a point with a coordinatewise adjoint representative. Swapping the pair gives the [mirror](NativePolarTransportMirror.lean). Projection is onto and unique over the first axis. For general points we obtain agreement of rows and exclusion of provable distinctness within a fibre. We do not select a global representative by choice.
2. [Regeneration](NativePolarTransportRegenerate.lean) proves the input tests for the reconstructed tables. [Single-reading recovery](NativePolarTransportSingle.lean) applies to both readings of either table. A common measurement determines both tables, the origin and the unit among pairs on that carrier. [Uniqueness](NativePolarTransportUnique.lean) also holds for fixed incidence and unit without fixing the second mark. These results use no assumed function selecting the mirror on the original carrier.
3. [Symmetry](NativePolarTransportSymmetry.lean) and [closure](NativePolarTransportClosure.lean) distinguish preserving all comparisons from identifying one signed kernel. The two tables are distinct and have the same label-preserving correspondences. Their pole behavior fixes the sign. The bootstrap equivalence has a supplied datum on one side and a closure certificate including the regenerated tests on the other. Neither implication constructs an initial model outright.
4. [The supported solution](NativePolarTransportSolution.lean) includes these implications in a [report](NativePolarTransportReport.lean) at every accepted level. The inherited input criterion is recovered from the evidence. The [final entry point](NativePolarTransportDual.lean) states exactly where coverage and settling are used. This is a conditional recovery of propositions inside the checked solution. It leaves the primitive selection problem, the complete complex scalar realization and the justification of those additional hypotheses open.
