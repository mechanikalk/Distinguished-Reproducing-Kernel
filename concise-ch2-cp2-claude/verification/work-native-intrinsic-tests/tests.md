# From projective motions to arithmetic

## Exactly what the geometry supplies

All objects are on one carrier `X`. A comparison table has type `X → X → X → Prop`. Its last argument is a label in the same carrier. Equalities of tables in the results mean agreement for every pair and every label.

The seven conditions in [PlaneTests](NativeIntrinsicTestPlane.lean#L31) concern only a binary relation `Q` and three marked points. A section at a point compares incidence against probes on the indicated ray.

| Condition | Required property |
| --- | --- |
| Origin | The row of $o$ is empty. |
| Symmetry | Each incidence holds in both directions. |
| Thin | Identical rows rule out inequality. This is a double negation. |
| TwoSections | Every point has the zero section at $e$ or is reached from the unit section by a parallel motion fixing the origin with a unique image of $e$. The zero section at $f$ pins the zero and unit intersections. The two rays have no cross incidence. |
| ExchangeAxes | An incidence correspondence exchanges the marked axes and fixes the diagonal rays specified by the corners. |
| Sweep | Points on the unit section can be carried onto the first ray by incidence correspondences. |
| ContactSlide | A single total relation along the $f$ pencil preserves parallel sections, takes $o$ to $e$ and takes some $r$ incident with $e$ to $o$. |

[Resolution and rotation](NativeIntrinsicTestSlice.lean) use the section, exchange and sweep conditions together. The [offset argument](NativeIntrinsicTestOffset.lean) builds the translation structure. The two legs of the slide also put the additive opposite of the unit in contact with it. This gives the earlier normalization `Anchor`. [plane_geometry_iff](NativeIntrinsicTestPlane.lean#L53) proves equivalence with the earlier geometric package in both directions. It does not establish that an arbitrary invariant table passes the seven tests.

## How the measurements arise

A shift is witnessed by a motion along a pencil that sends the origin to the requested offset. A scale uses an origin-fixing parallel correspondence with the requested image of the unit, with the zero case treated separately. The chart, contact and origin cases determine the directed row response $H$. Write the resulting relations in ordinary scalar notation only after these geometric constructions.

For a pair $x,y$, the proof recovers a denominator $d$, a cross term $c$, spread $t$ and quadrance $q$ by

$$
d=H(x,x)H(y,y),\qquad c=H(x,y)H(y,x),\qquad d\ne 0,
\qquad t d=c,\qquad t+q=1.
$$

The order of these factors matters in the derivation. `PointBalance` spells this out with three scales and one shift. `RowQuadrance` and `RowSpread` are its two projections. For the opposite sign the second point of each directed response is replaced by its additive opposite. The compact pair exists uniquely for every input. The opposite pair is unique where it exists, exactly on `FreePair`, which excludes contact with the additive opposite at either endpoint.

## How either reading recovers the operations

The central row and an exchanged pair whose label is absent from that row detect the incidence cut. The tests use all label-preserving correspondences. The decoder recovers the origin and unit and then reads the operation graphs. [PlaneRecovery](NativeIntrinsicTestConstruction.lean) proves agreement with the geometric constructions below.

| Graph | Construction |
| --- | --- |
| Multiplication | Use one probe whose response at the unit codes the second factor. Its response at the first factor codes the product. |
| Addition | For nonzero $x$, solve $xu=y$, read $v=H(u,e)$, then read $xv$. The zero branch returns $y$. |
| Subtraction | Solve the addition relation for the missing summand. |
| Inversion | Solve the product relation at the unit. Both orders agree and the inverse is unique for nonzero axial inputs. |
| Power | Close the seed $(o,e)$ under incrementing the exponent by the unit and multiplying the value by the base. The relation uses the generated exponents. |
| AND and OR | Restrict to multiplicative idempotents, proved to be the two points $o,e$. The operations are product and sum minus product. |

This is a relational construction. It makes no claim of real or complex exponentiation on arbitrary exponents. [plane_decoding](NativeIntrinsicTestConstruction.lean#L58) permits different valid second axes on the same incidence with the same unit. [plane_inverses](NativeIntrinsicTestConstruction.lean#L62) explicitly mixes a left reading from one graph with a right reading from the other.

## Which symmetries preserve the labels

For either constructed compact graph `A`, [marked_symmetry](NativeIntrinsicTestSymmetry.lean) proves

```lean
Transport A D ↔ Bridge Q Q D ∧ CentralLabels A D o
```

A bridge covers both sides and preserves incidence in both directions. The last condition compares every label on the origin row at every pair of corresponding points. [Aligning the axes](NativeIntrinsicTestAlign.lean) reduces the proof to a correspondence fixing the unit. The origin row then [fixes represented squares](NativeIntrinsicTestMarked.lean), which suffices to [fix both metric values](NativeIntrinsicTestFixed.lean). The two projections therefore have the same transports, and the transports preserve the opposite graph on its domain. The proof works before imposing commutativity.

For an *observed* graph, [OriginTests](NativeIntrinsicTestSaturation.lean) checks a centre, an exchanged test pair, thinness, sections and motions on detected mutual incidence, calibration of rows on one ray and propagation under all bridges preserving the origin labels. The last property is called `Saturated`. These are hypotheses for recognizing an arbitrary graph. They are consequences for either graph constructed from the plane. [origin_iff](NativeIntrinsicTestPlane.lean#L66) and [reading_tests_iff](NativeIntrinsicTestConverses.lean) prove necessity and sufficiency.

## Where commutativity and uniqueness enter

[DilationTriple](NativeIntrinsicTestIncidence.lean) examines nonzero axial triples $x,y,z$ for which one dilation takes $e$ to $x$ and $y$ to $z$. One incidence correspondence must work for that triple. Each point and its image must give a common incidence hit with the unit and its image as specified by `IncidenceWitness`. Witnesses may vary between triples. The three comparisons constrain a product and its reversed product at once. [dilation_abelian](NativeIntrinsicTestIncidence.lean) proves equivalence to commutativity under the recovered geometry.

[DualTests](NativeIntrinsicTestPair.lean#L28) conjoins this requirement with `PlaneTests`. For fixed $Q,e,f,o$, it is equivalent to existence of a formal datum with those marks and exactly that incidence. The explicit compact kernel is `Dual Q e true`. [tests_unique](NativeIntrinsicTestPair.lean#L70) allows a second datum to have different second axis and origin, proving the same origin and pointwise agreement of the compact kernels. It needs common incidence and the same unit. Without that restriction, global uniqueness and selection of the complex compact dual remain open.

[IntrinsicTestReport](NativeIntrinsicTestReport.lean) carries the implications into the supported levels. This retains the earlier hypotheses and the Lean rules used to check them. In particular the empty named-axiom lists do not establish a derivation of the logical framework itself.
