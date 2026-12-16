# Exact return through a shared point

**A local test on three old relationships forces a global quarter-turn.** In the algebraic compact-dual model, one surviving point-image pair extends to a single transformation preserving every entry of both tables. With simultaneous order reversal allowed as a symmetry, there is at most one nonempty invariant relation of surviving pairs. It has two images per active point. The proof keeps existence separate from uniqueness.

This is a proposed precise reading of “preserve all previous relationships” for a change between the two adjoint generators. The earlier whole-comparison rule does not by itself implement this reading. The construction below makes that difference testable.

## Reading the change of adjoint from the tables

Write \(K\) for the positive compact table, \(L\) for the negative table and \(o\) for the zero label. In the field model
\[
 K(x,y)=((1+h(x,y))^3,0),\qquad
 L(x,y)=(\operatorname{chartInv}((1-h(x,y))^3),0).
\]
The inverse is assigned zero at a zero denominator. These are algebraic tables on an affine chart with this convention at the pole. The pole is not an interior point of the hyperbolic ball.

The hyperbolic boost \(B_v(t,z)=(h(z,v),tv)\) and compact generator \(C_v(t,z)=(-h(z,v),tv)\) have opposite adjoint signs in a common metric. With the positive form the boost is self-adjoint and the compact generator skew-adjoint. In the indefinite form both signs switch. Each generator is skew for its own preserved form. See the [four identities](StreamPair.lean#L24).

These are homogeneous **generators**. For finite transformations with fixed coefficients, the [finite boost](../work-intrinsic-phase-growth/GrowthBoost.lean#L20) is self-adjoint in the positive form. The [finite compact rotation](../work-intrinsic-phase-growth/GrowthCompact.lean#L24) has adjoint given by reversing the direction. Its difference from its adjoint is twice the compact generator.

### A single comparison that detects a complex direction

The adjoint signs alone also hold when the scalar involution is the identity. A [mixed product on one orthogonal pair](GlueLocal.lean#L78) gives an additional test. Suppose \(K(x,y)=K(u,v)=o\), and the spatial components of
\[
 C_u B_y(0,x)\quad\text{and}\quad B_x C_v(0,x)
\]
agree. Since \(h(x,y)=-1\), those components are \(-u\) and \(-h(x,v)x\). Write \(a=h(x,v)\). Then \(u=ax\), so
\[
 -1=h(u,v)=a\,h(x,v)=a^2.
\]
Lean also obtains \(a^\dagger=-a\). The [two signs are distinct](GlueUniqueness.lean#L34), ruling out the identity involution. The same conclusion follows from any [surviving cell](GlueFixed.lean#L43) below. This distinguishes a complex direction in the scalar field from an ordinary rotation of a real plane. The mixed product equality is a condition in this short proof. The simultaneous rule below derives the full product identity for the resulting map.

### A comparison using the two tables

The new [nested comparison](GlueSigned.lean#L54) has a useful exact meaning.
\[
 \boxed{L(K(u,x),L(u,x))=o
       \quad\Longleftrightarrow\quad
       h(u,x)^\dagger=-h(u,x).}
\]
The two inner labels use the same ordered input and become the arguments of another comparison. The proof handles the inverse at a pole explicitly. It uses conjugation and both cubic readings to remove the possible cube-root ambiguity. It never assumes the cube is injective on all scalars.

[Candidate](GlueCandidate.lean#L23) asks for live \(x,u\) on the same ray and this nested zero. Ray membership uses equality or absence of a common compact zero. This test is equivalent to \(u=ax\) for a nonzero skew scalar \(a\). It is also equivalent on live inputs to [one spatial comparison](GlueCandidate.lean#L54) of \(C_uB_x\) with \(B_xC_u\) at \((0,x)\). It has no norm requirement. [Positive reproduction](GlueCandidate.lean#L74) supplies candidates at every active point.

## Why a triangle matters

An edge \(x\sim y\) means \(K(x,y)=o\). It is a compact orthogonality comparison on homogeneous lifts. The three affine points
\[
 (1,0),\quad (-1,1),\quad (-1,-2)
\]
are [pairwise linked](GlueTriangle.lean#L23) over every field admitted by the model.

Suppose \(u=ax\) and \(v=by\) are candidates. Because \(h(x,y)=-1\), their old zero survives precisely when
\[
 a b^\dagger=1,\qquad\text{equivalently}\qquad ab=-1.
\]
Starting from any candidate, [the next image is uniquely determined](GlueStep.lean#L31). The multiplier alternates between \(a\) and \(b=-1/a\). Retracing an edge works for every nonzero skew \(a\). This explains why checking old comparisons separately cannot fix the scale.

Now reuse three images around the same triangle. If their multipliers are \(a,b,c\), the three edges give \(ab=bc=ca=-1\). Cancelling gives
\[
 a=b=c,\qquad a^2=-1,\qquad a^\dagger=-a .
\]
[Triangle rigidity](GlueTriangle.lean#L66) actually needs the nested pole at only one vertex when all three correspondences are radial. [Overlap through common neighbours](GlueOrbit.lean#L47) propagates the result from a single old triangle to a surviving cell anywhere in the plane. No global linearity, bijection, choice of orientation, list of families or external normalization is used to do this.

## Which fixed point is unique?

There are three distinct objects here. The table \(K\) records the relationships. A radial fixed state in the earlier work is a set of points. The new relation \(M(x,u)\) records possible images of a point in a change of generator. Its update rules are as follows.

| Definition | Retention rule |
|---|---|
| [Update](GlueStep.lean#L22) | For every old edge through \(x\), the proposed \(u\) admits a continuation in \(M\) along that edge. |
| [Reuse](GlueReuse.lean#L24) | Continue any two edges through \(x\) together. If the other endpoints were also linked, their chosen images must retain that link. |
| [Recurrent](GlueFixed.lean#L22) | The cell belongs to some relation whose members all pass the Reuse rule. |

Both updates restrict cells to candidates. In the second rule the endpoint choices may depend on the tested pair. No global map is supplied.

* [Forward continuation implies equality with the update](GlueStep.lean#L55) because a neighbour continues uniquely back to the old cell. The [same proof applies to Reuse](GlueFixed.lean#L25).
* [Recurrent is the greatest fixed relation](GlueFixed.lean#L74), even if empty. It has the independently proved [description](GlueFixed.lean#L55)
  \[
    \operatorname{Recurrent}(x,u)\iff
    \operatorname{Candidate}(x,u)\ \land\ K(u,u)=K(x,x).
  \]
  The diagonal equality follows from reusing three zeros. No diagonal equality occurs in the definition of Reuse.
* [Every surviving cell](GlueReturn.lean#L24) extends to an onto map \(d\) preserving both full tables, with \(d^2=-I\), the mixed and signed product identities, and a common skew-adjoint operator \(J\) satisfying \(J^2=-I\) and \(C_{d(v)}=JB_v\).
* [The relation is invariant](GlueUniqueness.lean#L21) under surjective symmetries preserving the two tables or reversing both argument orders. [Any nonempty fixed relation closed under these symmetries equals it](GlueUniqueness.lean#L80). In fact, closure under conjugation at the first mark suffices. With a surviving \(i\), the two answers at each active \(x\) are exactly \(ix\) and \(-ix\). Each orientation by itself defines a fixed graph. [No individual answer at the first mark](GlueSymmetry.lean#L77) is fixed by the entire stabilizer including reversal.

Thus uniqueness concerns the **unoriented relation inside a given table**. The result permits the empty relation and does not identify a unique field, manifold, state of the universe or choice of sign.

## Recovering the old temperature and comparison records

Assume only that \(M\) continues individual links, so every member belongs to Update. The following are equivalent for this same \(M\).

1. The continuations pass Reuse.
2. At **one** live input \(x\), all its images remain [visible at the input's original scale](GlueFixed.lean#L84), \(K(x,x)\).
3. Visibility at every [stage-two scale](GlueStanding.lean#L50) is preserved in the forward direction.
4. [Every previous visibility relation](GlueStanding.lean#L63) is preserved in the forward direction.

The empty relation satisfies all four, so the existence theorem requires a retained cell. In a nonempty relation any cell forces the two reciprocal multipliers to appear at every live input. Visibility at \(K(x,x)\) gives \(N(a)\preceq 1\) and \(N(b)\preceq 1\) for their squared norms. The order is defined by represented norms. Since \(N(a)N(b)=1\), the [two bounds together force equality](GlueResolution.lean#L59) and then \(a=b\). This uses no total order on the fixed scalars.

The first mark occurs at stage one, and [its diagonal is generated at stage two](GlueStanding.lean#L38). The test therefore uses a scale already produced in the state. The scale can vary with the input. The [temperature test](../work-intrinsic-retained-state/HistoryResolution.lean#L27) allows the temperature reading to change under its ceiling. No scale common to an infinite sequence of reciprocal approximants is assumed.

Once the test passes, [all earlier observations agree in both directions](GlueStanding.lean#L22). A point and any recurrent image belong to exactly the same radial fixed states. [Nonemptiness](GlueBranches.lean#L67) is equivalent to existence of the earlier exchange and rotation witnesses inside every nonempty radial fixed state.

### Reproduction as a separate check

Let \(A\) be any positive reproducing sum for the compact chart. [The routed sum](GlueAverage.lean#L13) uses the same sample index in both factors.
\[
 R_{a,b}(x,y)=A_z\!\left[K(x,az)_1 K(bz,y)_1\right]
             =(1+a^\dagger b\,h(x,y))^3 .
\]
[The contraction theorem](GlueBranches.lean#L26) proves that for the reciprocal candidate pair, both \(R_{a,b}\) and \(R_{b,a}\) reproduce the compact table at all arguments. Even the nonunit alternatives pass these crossed tests. Let \(e\) be the first mark. Either of the following aggregate tests is equivalent to recurrence of the original candidate.
\[
 R_{a,a}(e,-e)+R_{b,b}(e,-e)=0,\qquad
 R_{a,a}(e,e)+R_{b,b}(e,e)=2K(e,e)_1.
\]
The excess in the second test is always a represented norm. This gives a check on the shared point using kernel products alone after the reciprocal pair has been identified.

### A layer with no field hypothesis

[The native argument](GlueNative.lean#L75) works on a returning ternary relation. Suppose the crossed action of two maps preserves all labels. If the old links at a nonempty row can be routed on both sides through one middle point, both images have the same comparison row. Two distinct neighbours suffice. Surjectivity is unnecessary.

With agreement at the origin, it is enough to find a shared middle point [separately for each finite batch](GlueHistory.lean#L85). The result is exact preservation of all labels by each map individually. If the radial fixed state is unique, [one generated resolution sees any given finite batch](GlueHistory.lean#L104). The middle point may vary between resolutions. These results concern crossed maps and a returning relation. They do not supply the complete field model.

## Model checks and the remaining issue

| Constructed model | Individual continuations | Nonempty recurrent relation | Original field contains every projection limit |
|---|---|---|---|
| [Ordered complex model](GlueModels.lean#L22) | Yes | Yes, two orientations per active point | [Yes](StreamSigns.lean#L64) |
| [Twisted model](GlueModels.lean#L41) | Yes, at every active point | No | No, since it even [lacks a scalar representing the limiting turn](StreamModels.lean#L41) |
| [Pythagorean complex model](GlueModels.lean#L65) | Yes | Yes | No, already at the first mark |

The twisted model satisfies whole comparison, the signed partner conditions, positive reproduction, unique radial closure, continuing growth and history persistence as previously defined. Its full candidate relation is a populated fixed point of Update. No nonempty relation survives Reuse. The older history condition describes the growth of the state. Requiring old visibility to survive the change of adjoint at every retained point is stronger. The model distinguishes these two statements.

The choice of a radial comparison and a nested pole formalizes the pointwise change of adjoint. The choice of Reuse formalizes simultaneous preservation of old relationships through shared points. Their status as necessary conditions of the primitive datum, and the existence of an admissible nonempty relation directly from that datum, remain open. The proof gives nonvacuous examples, a precise obstruction and an equivalence to the operator law. Neither an exhaustive family list nor an identification of the complete analytic CH²/CP² pair is used.

## Verification boundary

The [statement inventory](glue-propositions.md) covers **608 named theorems** and 27 source definitions in 160 local modules. The 21 new modules add 101 theorems and five definitions. Their roles are the routed average, the candidate cell, the individual and simultaneous continuation rules, and membership in a forward solution. None postulates the existence of a nonempty solution. The general algebraic proofs use the project's [involutive field interface](../work-field-witness/ClaudeField.lean#L10) with its explicit laws, equality decision in Prop, anisotropy and closure of sums of two norms.

* The [import check](glue-imports.json) inspects all local import headers and the 4,844 modules loaded for elaboration. None is Mathlib.
* The [kernel report](glue-audit.json) records 10,912 proofs among 14,889 declarations. Replay began in an empty environment with trust level zero. It rejected a corrupted proof and found no axiom dependencies or quotient primitives. This includes the three example statements.
* The [runner](run_glue.py) checked the 14 native shared-point statements in 3,719 declarations excluding both field-model namespaces. The uniqueness, global transport, stage-two and greatest-relation proofs together used 3,692 declarations. That check excludes the positive-average hypothesis, the Cauchy-stream equality, and the earlier phase recovery and example theorems listed in the runner. It does use the field interface.
* Both [membership passes](glue-replay.log) cover each replayed proof on the constructed table, the countable complex model and universally under whole comparison. The [recording rule](../work-intrinsic-comparison-range/RangeReturn.lean#L40) requires the proved proposition. A receipt retains the theorem's hypotheses. It cannot supply missing premises or establish the soundness of Lean's kernel.

The archive contains local sources, inventories and replay scripts. It depends on the separate checkout's pinned predecessor modules and Lean 4.29.1 toolchain for elaboration. From this directory run

```sh
python3 -B glue_imports.py
python3 -B run_glue.py --inventory
python3 -B run_glue.py --save
python3 -B glue_inventory.py
```
