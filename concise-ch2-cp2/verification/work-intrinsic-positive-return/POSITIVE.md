# Which operator belongs to which side?

In complex coordinates the CH² direction gives a boost \(B_v\). The CP² direction gives a compact generator \(C_v\). Their adjoint signs depend on which form is used to compare them. The [four identities in Lean](PositiveForms.lean#L29) use only a marked return `ReturnsAt K e f o`. They apply to the actual generators used by the [ordered product test](OrderedBase.lean#L57).

| Common reference form | Hyperbolic \(B_v\) | Compact \(C_v\) |
|---|---|---|
| \(H_+=s\bar t+h(x,y)\) | self-adjoint | skew-adjoint |
| \(H_-=s\bar t-h(x,y)\) | skew-adjoint | self-adjoint |

Here \(h(x,y)=x_1y_1^\dagger+x_2y_2^\dagger\). On homogeneous coordinates,

\[
B_v(s,x)=(h(x,v),sv), \qquad C_v(s,x)=(-h(x,v),sv).
\]

Take \(p=(1,0)\) and \(q=(0,v)\). Both send \(p\) to \(q\). Applied a second time they return \(h(v,v)p\) and \(-h(v,v)p\), respectively. For a unit direction this gives \(B_v^2p=p\) and \(C_v^2p=-p\). The [uniqueness proof](PolarCodeForced.lean#L24) fixes only the spatial block \(sv\) and recovers the other block from adjoint tests at the base. The two choices coincide only for \(v=0\).

The sign change is in the first coordinate. Each generator is **skew-adjoint for the form of its own geometry**. For example, \(H_-(B_vx,y)=-H_-(x,B_vy)\). The self-adjoint description of the boost uses the common positive reference form. These statements concern generators on homogeneous coordinates. A global isometry of the chart is a different object. The proof reuses [the scalar-code computation](PolarCodeDual.lean#L25). Each scalar code represents a unique axial label. Equality means that the represented labels coincide.

## What couples the two sides?

[The main theorem](PositiveEntry.lean#L33) tests two conditions together on a returned table. In formulas we abbreviate the graph `K x y a` by \(K(x,y)=a\), and write \(D(x)=K(x,x)\).

1. A **single positive mixture** of two-step comparisons reproduces four specified entries exactly.
2. From **every finite history containing a nonunit diagonal** we can reach a new diagonal whose next comparison is already determined by an old one.

Together these are equivalent to central two-step growth from some point and classification of every point as interior, on the unit boundary, or exterior. Central growth means a finite nonempty batch on the central orbit admits a fresh intermediate row. One central motion applied twice carries the starting point through that row to an old point in the batch. See [the orbit condition](OrderedGrowth.lean) and [the coverage proof](PositiveCoverage.lean#L59).

Both tests can also be stated together using only \(K\), without naming an origin, frame, temperature, operator, or scalar. The [definition `positive_joint`](PositiveJoint.lean#L29) asks for a comparison with different reversed output and a constant row of value \(e\) for which

\[
  \forall x\,\exists y,\qquad D(D(y))=K(D(x),e).
\]

The [equivalence](PositiveExpansion.lean#L47) uses the marked return. [Carriage](PositiveCarry.lean#L63) permits a correspondence to move the labels along with the points.

[The operator conclusion](PositiveEntry.lean#L40) holds for every admissible marking of this table. There is one phase \(i\) with \(i^\dagger=-i,\ i^2=-1\) working for every direction and every ordered word. In particular, with \(d(v)=iv\),

\[
C_{d(v)}B_w=B_v C_{d(w)},\qquad
C_{d(v)} C_{d(w)}=-B_v B_w .
\]

The [converse for arbitrary direction maps](OrderedProducts.lean#L58) forces scalar multiplication by such a phase. There are [two orientations](OrderedPhase.lean#L61), \(i\) and \(-i\). The common scalar operator \(J=iI\) is [skew for both forms](OrderedComplex.lean#L32). [In the product identities](OrderedComplex.lean#L63), \(C_{iv}=JB_v\) with \(J^2=-I,\ J^4=I\). On the affine point chart the motion is \(v\mapsto iv\), keeping the leading coordinate fixed. It preserves both dual comparisons, projective quadrance and spread, and squares to the half-turn. No enumeration of geometric families enters this argument.

## Why four entries suffice to detect asymmetry

[`positive_mix`](PositiveBase.lean#L28) builds a finite sum of \(K(x,z)K(z,y)\) over samples \(z\), allowing norm weights. It uses the addition, multiplication and norm relation recovered from incidence. [`positive_return`](PositiveBase.lean#L36) requires agreement on every entry. [Encoding and decoding](PositiveModel.lean#L52) prove equivalence to the existing positive reproducing average in field models.

[`positive_four`](PositiveBase.lean#L40) requires agreement only at \((o,o),(o,e),(o,-e),(e,e)\), with respective outputs \(1,1,1,8\). The [exact equivalence](PositiveConstruct.lean#L55) with an asymmetric pair goes both ways.

* For a sample with fixed axial comparison \(a=h(z,e)\), the excess \((1+a)^3+(1-a)^3-2=6a^2\) is a norm. Its vanishing forces the two oriented readings at the unit to be one. The [`positive_balance` invariant](PositiveBalance.lean#L30) passes this implication through sums and norm weighting, including zero weight. If all samples were of this kind, the first three targets would force the last output to be 1. A moved comparison instead gives an asymmetric raw label by [testing three translates](PositiveSampleMove.lean#L28).
* Conversely, from a moved comparison obtain a nonzero skew scalar \(s\). Put \(q=s+1/s^\dagger\) and \(c=qq^\dagger\). The proof makes \(c-1\) a norm. [Samples](PositiveBlock.lean#L30) at \(\pm q\) with weight 1 and \(\pm e\) with weight \(c\) give first three readings \(z=2+2c\) and last reading \(b=2(1+c)^3+64c\). The excess \(h=b-8z\) is a norm. Multiply the four weights by 7, add the origin with weight \(h\), and divide by \(7z+h\). [The same normalization](PositiveDilute.lean#L61) works in all four cells.

This construction gives a four-cell witness. Full positive reproduction implies the test by restriction. The proof uses the existing compact cubic throughout.

## Growth, temperature and the stronger test

The [first diagonal](PositiveStep.lean#L33) follows already from return. For \(d=D(x)\), \(K(d,e)\) has the form \(D(z)\). [`positive_ladder`](PositiveStep.lean#L29) asks for a second diagonal so that \(z=D(y)\) is possible. The [intermediate label](PositiveStep.lean#L43) \(t=D(y)\) is unique and satisfies \(t^2=d\). Several points can have the same diagonal.

[`positive_expand`](PositiveExit.lean#L29) says that any finite batch \(S\) containing a nonunit diagonal has **some** old nonunit diagonal \(d\in S\) and a new diagonal \(t\notin S\) such that \(D(t)=K(d,e)\). [Singletons give the converse](PositiveExpansion.lean#L28). For the forward construction from the ladder, iterate the roots until the first exit. In [every full reply](PositiveExpansion.lean#L54) the new label differs in row from every old label and all old comparisons retain their exact outputs. This enlarges the set of observed labels inside a table. It does not entail a time evolution of the entire space.

The [pointwise equivalence](PositiveHeat.lean#L56) identifies the second diagonal with a norm weight \(w\) satisfying \(d^3w^2=1\), the \((3,2)\) response. In the project's convention \(T=b/(2a)\) this corresponds to \(T=1/3\). No temperature occurs in the table test. At [arbitrarily late depths](PositiveExpansion.lean#L71), for any noncentral \(x\) and finite batch, one finds a new row \(t\) with \(t^{2^k}=D(x)\). For every natural \(n\) the weight \(t^{-n}\) gives exactly the response indices with \(nb=a2^k\). This is an algebraic law for weights. A physical temperature history, freeze, restart and absolute length scale remain open.

## Separating the requirements

[Four closed examples](PositiveExamples.lean#L52) test the implications. The symbols in the last column refer to the [cycle with a fixed nonorigin point](OrderedCycle.lean), which is equivalent to the ordered product test. A free quarter-turn of two real coordinates does not meet this fixed-point requirement.

| Constructed example | Four cells | New diagonal test | Cycle |
|---|---|---|---|
| Real line as scalar field | No | Yes | No |
| Twisted field | Yes | No | No |
| Complexification with a missing response | Yes | No | Yes |
| Constructed complex field | Yes | Yes | Yes |

The twisted example also satisfies full positive reproduction, radial uniqueness, ordinary expansion and the existing history condition. Those constraints together leave room for failure of the cycle. The last example fails `Flow.ClosedTable`. The [classification in field coordinates](PositiveExamples.lean#L32) assumes the existing axis correspondence and gives complexification over a fixed field with every fixed scalar or its negative represented as a norm. The analytic complex field and the initial choice of compact cubic remain to be derived.

An independent [area test](PositiveExamples.lean#L41) works in a field model with a positive reproducing average \(A\). The definitions `positive_area_reading`, `positive_area_gram` and `positive_area_det` encode
\[
R_a(z)=a^\dagger z+a z^\dagger,\qquad
G(a,b)=3A_v[R_a(v_1)R_b(v_1)]=a^\dagger b+ab^\dagger,\qquad
\det G_{a,b}=-(a^\dagger b-ab^\dagger)^2 .
\]
A [nonzero determinant exists](PositiveAreaDet.lean#L31). A square root of one such determinant yields the unit phase. Equivalently, [two evaluations](PositiveArea.lean#L100) reproduce \(G\) for all \(a,b\), with nodes \((1+i)/2,(1-i)/2\). This supplies an alternative test for the cycle without requiring the second diagonal at every point.

## What is still assumed?

* `ReturnsAt` includes the trial conditions on a constant row, origin, axis orbit, orientation and swap, and agreement with the reconstructed reading. The main result is an equivalence under this return. It does not derive all of `ReturnsAt` from nonemptiness.
* Under the earlier `Repeat.Law`, [the joint condition reduces exactly to unit coverage](PositiveEntry.lean#L66). [Reports plus radial uniqueness](PositiveRegion.lean#L53) prove coverage. With reports alone the current proof gives pointwise double negation and [an exact contact test](PositiveRegion.lean#L71). No step silently removes a double negation. The constructed example of joint success establishes existence directly, independently of this sufficient route.
* [Recording twice](PositiveEntry.lean#L60) is equivalent to a verified bit for both tests. A recorded implication still needs its antecedent to yield its consequent. In particular, the twisted model excludes even early membership of the joint proposition.

## Verification

The [statement inventory](positive-propositions.md), [dependency audit](positive-audit.json), [closure index](positive-closure.json), [import list](positive-imports.json) and [replay log](positive-replay.log) cover this separate copy. The extension adds 36 modules, 114 named theorems and ten definitions. The combined count is 346 local modules, 1,231 named theorems, five generated proofs and 81 explicit definitions. Every local axiom list is empty.

* The elaborator loaded 4,844 modules and no Mathlib. The kernel replay started with zero imports and zero trust. It checked 15,367 submitted declarations and regenerated recursors for 15,619 declarations in total. The replay excludes axiom declarations and quotient primitives. A deliberately damaged proof was rejected.
* The 81 new native proofs together use 6,752 declarations outside the field-model namespaces. The adjoint signs use 2,701, four-cell equivalence 2,776, pointwise temperature equivalence 2,738, expansion equivalence 2,834 and joint solution 3,607. The field-model two-evaluation theorem uses 231.
* For each of 11,571 proofs the runner checks verified-bit membership and a unit label at step one and in every nonempty radially closed fixed state, on the constructed table, the countable complex model and universally under `WholeComparison`. This checks Lean terms under the kernel's type theory. It leaves the kernel rules in place.

### Rechecking

Run in this directory with the pinned Lean 4.29.1 installation and sibling verification directories. The archive includes the local sources, scripts and reports. Upstream compiled imports and the toolchain are separate dependencies.

```sh
python3 -B run_positive.py --save
python3 -B positive_imports.py --save
python3 -B positive_inventory.py
python3 -B positive_closure.py --save
```
