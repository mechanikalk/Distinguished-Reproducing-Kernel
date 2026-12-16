# The two adjoints and the central quarter-turn

[Adjoint identities](PolarCodeDual.lean#L25) · [Why the sign is forced](PolarCodeForced.lean#L24) · [Two-point criterion](PolarThermalIff.lean#L30) · [Proof inventory](polar-propositions.md) · [Replay log](polar-replay.log)

## Which operator belongs to which geometry?

On the same positive Hermitian form, the CH² boost is self-adjoint and the CP² rotation is skew-adjoint. When the indefinite form is used, both signs reverse. Each generator is skew-adjoint for the form its own geometry preserves.

Write \(h(x,y)=x_1y_1^\dagger+x_2y_2^\dagger\). Put the distinguished coordinate first, so a homogeneous vector is \((t,x)\). The two forms and generators are
\[
 H_\pm((t,x),(s,y))=t s^\dagger\pm h(x,y),\qquad
 B_v(t,x)=(h(x,v),tv),\qquad C_v(t,x)=(-h(x,v),tv).
\]

| Generator | \(H_+\) on the compact side | \(H_-\) on the hyperbolic side |
|---|---|---|
| CH² boost \(B_v\) | Self-adjoint | Skew-adjoint |
| CP² rotation \(C_v\) | Skew-adjoint | Self-adjoint |

Here self-adjoint means \(H(Dx,y)=H(x,Dy)\). Skew-adjoint inserts a minus sign on the right. The assignment of CH² and CP² is the interpretation of the two algebraic signs in the paper's complex realization. The proof itself works more generally.

### What forces the operators

Fix the spatial block \(tv\) and allow the remaining entry \(L(x)\) to be any function. Write \(D(t,x)=(L(x),tv)\), \(b=(1,0)\), \(q=(0,x)\). The [base comparisons](PolarCodeRead.lean#L23) give
\[
 H_\pm(Dq,b)=L(x),\qquad H_\pm(q,Db)=\pm h(x,v).
\]
Thus the adjoint tests on this one family of vector pairs force the value of \(L\) on every input. No linearity of \(L\) is needed. If the two answers agree even at \(x=v\), then \(v=0\) by anisotropy and cancellation of doubling. The [global identities](PolarCodeDual.lean#L25) verify both answers for arbitrary inputs. The choice to investigate off-diagonal generators with this spatial block comes from the compact-dual construction. Uniqueness is within that class.

### What is supplied by the datum

The proofs above have only the marked return hypothesis `ReturnsAt K e f o`. A table entry `K x y z` says the comparison of \(x,y\) returns label \(z\). The relation \(Q(x,y)\) is `K x y o`. Marked return includes a trial at the marks and agreement with the saturated joint reading. Its [equivalent expansion form](RowsFold.lean#L37) uses the incidence spine, preservation of each old finite batch with a fresh diagonal output, and an area condition on the marked grid. These conditions are substantive. A nonempty set alone does not give them.

1. A [scalar code](PolarCodeBase.lean#L21) is a predicate that holds at exactly one axial label. Two codes are equal in the calculation when they share that label, equivalently when they agree at every label. This is an equivalence relation, with an equality alternative in `Prop`.
2. [One intercept construction](PolarCodeCut.lean#L23) gives [callable operations](PolarCodeOps.lean#L22) on codes. The [laws](PolarCodeLaws.lean#L22) include inverse for nonzero inputs, zero inverse at zero, conjugation, anisotropy and representation of sums of two norms. The proof uses no witness selector, external field, or quotient primitive.
3. [The two columns](PolarCodeChart.lean#L39) realize every pair of codes and [give the formula for \(h\)](PolarCodeChart.lean#L47). [The Gram table](PolarCodeChart.lean#L70) recovers the compact zero test, Hermitian symmetry and closure of entire rows under linear combinations.
4. Equal codes need not be identified by Lean equality of predicates. The [earlier criterion](RowsInternal.lean#L76) for a field with ordinary equality on the original axial subtype still involves a callable intercept returning representatives. The code proofs avoid that requirement for the four adjoint identities.

## Where the complex phase enters

The two adjoint signs already hold before a central quarter-turn has been found. `CentreRoots K` says each central involution of the table has a central square root, with equality tested on incidence rows. Under marked return, the following are equivalent.

| Test | What must hold |
|---|---|
| [Spatial turn](RowsTurnRoots.lean#L75) | Some nonzero row stays on its ray under the spatial quarter-turn. |
| [Polarity](PolarSpectralPolarity.lean#L67) | A total relation respects the turn, is self-adjoint on compact zero tests, has a nonzero image, and sends a whole nonzero pencil to the origin. |
| [Symmetries](PolarSpectralDirections.lean#L68) | All table symmetries commuting with the spatial turn preserve a common nonzero direction. |
| [Thermal readings](PolarThermalIff.lean#L30) | Two axial points \(x,y\) have \(xy=1\), \(K(x,y,o)\), and both admit the represented response at \(T=1/3\). |

When these tests succeed, there are [exactly two orthogonal directions](PolarSpectralTwo.lean#L25) fixed as rays by the centralizer of the turn. The [two complementary projectors](PolarSpectralResolution.lean#L60) are self-adjoint, commute with the turn and are exchanged by reflection. [No nonzero direction](PolarSpectralTwo.lean#L65) is fixed by the entire symmetry group.

In any matching field coordinates, [the scalar test](RowsPhase.lean#L32) is \(i^2=-1,\ i^\dagger=-i\). The [same pair of thermal readings](PolarEntry.lean#L30) detects exactly when one map \(d\) works in both ordered identities for every \(v,w\),
\[
 C_{d(v)}B_w=B_vC_{d(w)},\qquad C_{d(v)}C_{d(w)}=-B_vB_w .
\]
The earlier [product calculation](RowsOperators.lean#L32) identifies \(d(v)=iv\) and gives the common skew-adjoint \(J\) with \(J^2=-I\) and \(C_{d(v)}=JB_v\). A scalar phase and the spatial turn act differently.

### Why two readings suffice

Let \(D_x\) be the compact diagonal label. The existing weights at \(T=1/2\) and \(T=1/4\) satisfy \(W_1=D_x^{-1}\), \(W_2=D_x^{-2}\). Halfway in inverse temperature is \(T=1/3\). [The new identity](PolarThermalMean.lean#L28) gives
\[
  D_x^3 w^2=1\quad\Longleftrightarrow\quad w^2=W_1 W_2
\]
for \(w\) in the represented norm cone. The [direction criterion](PolarThermalMean.lean#L54) combines the two geometric means and the symmetry condition without field coordinates.

* **From the readings to the phase.** On the axis the compact zero gives \(xy^\dagger=-1\). With \(xy=1\) this forces [the skew sign](PolarThermalPair.lean#L43). Each response gives a fixed square root of \(1+N(x)\) or \(1+N(y)\), where \(N(y)=yy^\dagger\). Since \(N(y)(1+N(x))=1+N(y)\), their ratio gives a fixed square root of \(N(y)\). [Normalizing \(y\)](PolarThermalPair.lean#L61) supplies the unit skew phase.
* **From the phase to the readings.** [The table's numerals](PolarThermalTriangle.lean#L30) satisfy \(3^2+4^2=5^2\). In scalar notation the constructed pair is \(x=(4/3)i,\ y=-(3/4)i\). Then \(1+N(x)=(5/3)^2\) and \(1+N(y)=(5/4)^2\). [Applying the construction to both legs](PolarThermalRatio.lean#L50) gives both responses internally. For a numerical check, in the compact cubic chart the weights are \((3/5)^9\) and \((4/5)^9\), respectively.

### Which stronger conditions change the answer?

[Exact lifting](PolarLiftRule.lean#L22) asks whether every onto compact-label-preserving exchange of axes admits a map on the same rays returning the first mark after two steps. In the field comparison, this is [equivalent](PolarLiftRule.lean#L59) to `ComplexOverFixed F`. It yields [one common factor](PolarLiftRule.lean#L29), a self-adjoint involution on the full plane and preservation of both tables. In the homogeneous calculation [one shared return factor on two rays](PolarHomSwap.lean#L90) matters. [A twisted model](PolarHomControl.lean#L117) admits all the corresponding exchanges with separate factors, yet fails the shared-factor test at an explicit point.

[Global thermal representation plus an asymmetric label](PolarEntry.lean#L47) is equivalent in matching coordinates to `ComplexOverFixed F` together with the requirement that at least one of \(a,-a\) be a represented norm for each fixed \(a\). This describes a complex extension of a fixed field. Completeness of that field and its identification with the analytic reals remain open.

| Closed result | Consequence |
|---|---|
| [Opposite outcomes](RowsExamples.lean#L30) | Marked return and a unique radial fixed set occur both with and without the phase. The adjoint identities hold in both cases. |
| [Constructed model](PolarExamples.lean#L41) | Every point admits the midpoint response and some pair of labels is asymmetric. |
| [Strict separation](PolarExamples.lean#L53) | A model with reproduction, exact lifts and the two thermal readings lacks the midpoint response at the unit. |

A bound on temperature alone supplies no proof that a particular response is represented. The remaining selection question is which further constraint of the intended full reproduction forces the pair. The finite expansion law already present in `ReturnsAt` is compatible with both outcomes. A physical energy scale or a unit of length has yet to be derived.

## What the audit checks

[The combined audit](polar-audit.json) covers 272 local modules, including 39 new ones. The 233 earlier Lean sources agree byte for byte with the preceding archive. The [inventory](polar-propositions.md) lists the elaborated statements of 1,001 named theorems, 52 explicit definitions, five generated proof terms and 15 generated match definitions. Of these, 127 named theorems and 18 definitions were added here. Definitions describe constructions and tests. The inventory retains the hypotheses of every implication.

* **Elaboration.** [The import check](polar-imports.json) examined the source headers and 4,844 loaded modules. The two upstream project imports are `TurnAdjoint` and `GrowthModel`. The runner imports `Lean` for the audit. No Mathlib module was loaded.
* **Replay.** The runner submitted 15,093 declarations, including 11,330 theorem proofs, to an empty Lean kernel environment with zero imports and trust level zero. With regenerated recursors the kernel checked 15,346 declarations and rejected a deliberately corrupted proof. The [closure index](polar-closure.json) records the owner, declaration kind and type of every submitted term. The proof dependencies contain no axiom declarations, including `propext`, `Classical.choice` and `Quot.sound`. They use no quotient primitive.
* **Dependence on a field.** The 83 new native theorems and five generated proofs have a combined dependency closure of 3,310 declarations outside both field-model namespaces. The two adjoint and uniqueness proofs together use 2,698 declarations. The two-response equivalence uses 3,122. The field comparisons and explicit models have separate dependencies.
* **Membership.** For each of the 11,330 proof terms the audit checks a verified bit, then a unit label present from step one and in every nonempty radially closed fixed state. It checks both statements on the constructed table, the countable complex model and universally under `WholeComparison`. The recording rule consumes a proof of the proposition. Recording a theorem of the form \(A\to B\) establishes membership of the implication. It supplies no witness for \(A\). The verification still relies on Lean's type theory and kernel.

### Rechecking

From this independent directory, use the pinned Lean 4.29.1 setup and sibling verification directories. The archive contains the source and audit results. The upstream project imports and toolchain must be available separately. The runner reads the local source files directly and does not use their compiled objects.

```sh
python3 -B run_polar.py --save
python3 -B polar_imports.py --save
python3 -B polar_inventory.py
python3 -B polar_closure.py --save
```
