# From incidence to the two readings and back

[bootstrap_channels](NativePolarReturnRecovery.lean) starts with a binary incidence relation \(I\) and three marks \(e,f,o\). It proves an equivalence. Passing the slide test is equivalent to having the returned state built at these marks together with successful decoding from each of its two compact measurement graphs. [reproducing_recovery](NativePolarReturnRecovery.lean) quantifies the marks existentially. [reproducing_corner](NativePolarReturnTests.lean) supplies the second route into the same result.

## What is tested

A row records all incidences of a point. The pencil at \(k\) consists of \(k\) and points sharing no neighbour with \(k\). Two points have the same reading on that pencil when their rows agree there. A parallel is a relation covering both sides that preserves and reflects equality of readings on each pencil with a nonempty pivot row in the sense of \(\neg\mathrm{Origin}\). A slide along \(f\) also preserves the individual reading on that pencil. An incidence bridge covers both sides and preserves and reflects the incidence of every pair of related inputs.

Both tests use [MotionCore](NativePolarReturnMotion.lean).

1. The row of \(o\) is empty. Take \(o\) and the images of \(e\) under parallels fixing \(o\). Incidences from this set reverse.
2. A bridge exchanges \(e,f\) and fixes every point on each corner pencil. A corner reads like \(e\) on the first pencil and like \(f\) on the second.
3. Each point \(x\) can be carried by some bridge into the image set. For the chosen output, every other preimage \(z\) satisfies \(\neg(x\ne z)\). The proof keeps the double negation.
4. Each point has the same first reading as some member \(a\) of the image set. Any point with that reading and no incidence to the accessible transverse probes equals \(a\). Those probes are members of the transverse image set lying on the transverse pencil.

Under the common conditions one live incidence anywhere forces the pivot row to be nonempty in the sense above. With a slide taking \(o\) to \(e\), [axis_iff](NativePolarReturnAxis.lean) identifies the image set exactly with the first pencil. The proof recovers axial separation, detection of the origin by two pencils and the geometric structure called Spine. [motion_converse](NativePolarReturnConverse.lean) proves the converse. The earlier requirement that weak pivot motions preserve absence of common neighbours can also be discharged using [PencilSketch](NativePolarReturnPencil.lean).

## Two ways to force commutation and normalization together

**Slide test.** Compose any two origin-fixing parallels in both orders at \(e\). Demand a common slide along \(f\) taking the outputs to \(r,s\), with \(I(r,e)\) and a second slide along \(f\) taking \(o\) to \(e\) and \(s\) to \(o\). At the identity pair this supplies the live incidence and unit slide. [ReturnsTo.anchor](NativePolarReturnSlide.lean) derives normalization. Applying this to a general pair forces the two results to agree and gives commutation. The converse strengthens the existential test to a comparison valid for every choice of the slides.

**Corner test.** Supply a live edge and a slide from \(o\) to \(e\) along \(f\). Seek a single incidence bridge \(D\) taking some corner to some corner. Require the following [response](NativePolarReturnLaw.lean) for every origin-fixing parallel \(M\). When \(M(e,t)\), \(D(x,y)\) and \(M(y,z)\) hold, require
\[
  (x\ \text{on the first pencil}\ \land I(t,x))
  \quad\longleftrightarrow\quad
  \operatorname{HalfTurn}(e,z).
\]
A half-turn here is witnessed by a nontrivial parallel involution on rows fixing an origin. This is an extra test on the bridge. Preservation of all incidences alone would allow the identity on any relation.

Before imposing the corner comparison, [return_branches](NativePolarReturnBranches.lean) proves that such a response over a spine is equivalent to commutation together with either contact of the pivot with its opposite or a pivot loop. The result classifies the alternatives conditionally. It gives no independent existence proof for a loop model. The [corner comparison](NativePolarReturnCorner.lean) fixes the pivot exactly, selecting contact, and fixes the transverse mark up to its row. Normalization and absence of loops follow.

## The whole table and the arithmetic

The incidence \(I\), the labelled comparison table \(K\), and the symmetries acting on \(K\) play different roles. [ReturnsCorner.coherent](NativePolarReturnTransport.lean) shows that each qualifying return carries the full reconstructed table, its residue, the operation graphs, and the two signed measurement graphs with their domains. For a graph-valued comparison the action moves both input points and the output label consistently.

The [canonical relation](NativePolarReturnCanonical.lean) is the union of all qualifying returns at fixed marks. It is itself a return. Saturating any witness by equality of output rows gives that same relation \(R\), and
\[
 (R\circ R)(x,y) \quad\longleftrightarrow\quad
 \forall t,\ I(x,t)\leftrightarrow I(y,t).
\]
With separated rows, all witnesses agree pointwise. This does not select a unique incidence structure or a unique choice of marks.

The starting tests refer only to incidence and relations on the carrier. The forward proof builds the projective operations needed to form the ratios. Using the recovered pairing \(P\), the [measurement convention](../work-native-signed-measures/signed-measures.md) is
\[
 H_\pm(x,y)=1\pm P(x,y),\qquad
 t_\pm(x,y)=\frac{H_\pm(x,y)H_\pm(x,y)^*}{H_\pm(x,x)H_\pm(y,y)},\qquad
 q_\pm(x,y)+t_\pm(x,y)=1.
\]
Here \(q\) is quadrance and \(t\) is spread. The compact graph is total. On the other sign both points must avoid contact with their opposites. This is the algebraic domain of the ratio. Selecting the interior of a complex hyperbolic ball takes further work.

For the reverse direction take either complete compact graph \(A\) on the same carrier, without a tag identifying which projection it is. [Contact](../work-native-intrinsic-limits/NativeFlowChannel.lean) detects incidence at a pair when its output value is absent from some entire row. The diagonal and missing values identify the unit. The [arithmetic decoder](../work-native-paired-actions/NativePairedActionsArithmetic.lean) then recovers addition by slides, subtraction by solving addition, multiplication by actions, powers with exponents marked by unit steps, AND and OR on idempotents, and two-sided reciprocals on nonzero scalars. These are graphs of operations. The logical connectives of the proof language are still used.

[recover_return](NativePolarReturnRecovery.lean) also proves that every original return witness still qualifies on the decoded relation and conversely. [polar_repeat](NativePolarReturnReturn.lean) preserves the same return graph through any iteration of the specified reconstruction steps. The reverse proof uses a complete compact graph. It does not address decoding from a partial negative graph alone.

## What remains to be derived

The proof establishes mutual recovery under stated conditions. It uses the specified response rule Walk. It remains to derive the shared conditions, one return criterion and the rule from the proposed primitive datum, and establish which incidence class is selected across carriers. The [supported book](NativePolarReturnSolution.lean) is equivalent to Three and agrees pointwise with its predecessor. The [drawing results](NativePolarReturnDual.lean) retain the separate coverage, settling and sweep hypotheses where used. Full complex realization and a derivation of the ambient inference rules remain open.
