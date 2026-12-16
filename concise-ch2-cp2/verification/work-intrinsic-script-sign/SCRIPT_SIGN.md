# How the two generators reproduce a common action

[Adjoints](PositiveForms.lean#L29) · [Return theorem](ScriptSignEntry.lean#L59) · [Examples](ScriptSignModels.lean#L32) · [Proof inventory](sign-propositions.md) · [Earlier dependencies](BASIS.md)

## Which side is self-adjoint?

Use the positive Hermitian form to compare the two generators. The CH² boost is self-adjoint and the CP² rotation is skew-adjoint. Changing the reference form reverses the assignments. In particular each is skew-adjoint for the form preserved by its own geometry.

Write \(h(x,y)=x_1y_1^\dagger+x_2y_2^\dagger\) and \(H_\pm((s,x),(t,y))=st^\dagger\pm h(x,y)\). These are the [four simultaneous identities](PositiveForms.lean#L29) on the recovered homogeneous coordinates.

| Generator | \(H_+\) | \(H_-\) |
|---|---|---|
| Hyperbolic \(B_v(s,x)=(h(x,v),sv)\) | self-adjoint | skew-adjoint |
| Compact \(C_v(s,x)=(-h(x,v),sv)\) | skew-adjoint | self-adjoint |

The labels CH² and CP² refer to the complex realization. Lean proves the identities for the algebraic generators under `ReturnsAt K e f o`. The proof uses the recovered involution. The [uniqueness result](PolarCodeForced.lean#L24) fixes the lower block \(sv\) and forces the upper block in that class.

For a unit coordinate direction restrict to the plane it spans with the leading coordinate. Then
\[
B=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
C=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
\]
Here \(B^2=I\) and \(C^2=-I\) on the plane. These real matrices illustrate why the signs alone cannot select a complex scalar. The stronger question is whether **one phase works simultaneously for every direction and every ordered product**, with the original comparison labels retained.

## A condition on the whole table

Write \(K(x,y)=z\) for `K x y z`. The existing `ReturnsAt` requires a trial at the marks (constant row, origin, axis orbit, orientation and stable swap) and agreement with the saturated joint reading. `WholeComparison` permits any successful marking. `Links K` reads incidence from the comparisons.

A linked pair \((M,N)\) consists of two total, onto relations preserving alignment with every line through the origin. For every \(Mx=u\) and \(Ny=v\) they preserve both ordered readings
\[
 K(u,v)=K(x,y),\qquad K(v,u)=K(y,x).
\]
Each equality keeps the output label itself. The notation allows several representatives of an image.

[`script_sign_history`](ScriptSignHistory.lean#L35) asks whether every finite nonempty collection of linked pairs admits a fresh linked pair \((A,B)\) whose repetition realizes one of the old pairs. For every old transition of the chosen pair there must be an intermediate point on the corresponding leg. The same \(A,B\) must work on the entire table.

The [unmarked theorem](ScriptSignEntry.lean#L34) proves that on a whole returned table this is equivalent to each of the following.

* Every linked pair has a linked square root. Its two squares agree exactly with the old actions after allowing outputs with identical incidence rows.
* [`script_sign_growth`](ScriptSignGrowth.lean#L34) holds at some point \(x\). For every finite sample containing a reachable endpoint, a single first leg takes \(x\) to a fresh intermediate point and then to some old endpoint.

The second condition already forces growth at every nonorigin point. [The proof for a finite history](ScriptSignHistory.lean#L42) gives more than a new name. On each leg, at every nonorigin input, the new output differs in incidence row from every old output. This enlarges the observed relationships inside one table. It gives no law for the physical expansion of space.

## What the condition forces

For every admissible marking, the following statements are equivalent to that history condition.

1. [Every recovered scalar has a square root](ScriptSignPair.lean#L33). This includes the origin.
2. [Every monic quadratic has a solution](ScriptSignReturn.lean#L65). In fact [all quadratics](ScriptSignEntry.lean#L46) with nonzero leading coefficient split. The roots \(u,v\) may coincide. The proof gives \(a(u+v)+b=0\), \(auv=c\) and the equivalence \(ax^2+bx+c=0\iff x=u\lor x=v\).
3. [The earlier joint test](ScriptSignHistory.lean#L68) holds. There is an asymmetric entry and a constant row with value \(e\) such that, writing \(D(x)=K(x,x)\), every \(x\) admits \(y\) with \(D(D(y))=K(D(x),e)\). Equivalently we have [positive reproduction at four entries and diagonal growth](ScriptSignReturn.lean#L59).
4. [A four-cycle fixing a nonorigin point and the response at every point](ScriptSignLaw.lean#L85) both exist. The response is \(d^3w^2=1\) with a norm weight \(w\) for the diagonal \(d\), corresponding to \(T=1/3\) in the project's convention.

To see how the algebra enters, take a scalar \(x=ud\) with unit \(u\) and represented norm \(d\). [Halve the unit motion and take a fixed square root of the radius](ScriptSignPolar.lean#L60). Their product squares to \(x\). Conversely [the norm of a root](ScriptSignConverse.lean#L41) recovers the unit and sign tests. For a finite history each nonzero multiplier has two distinct opposite roots, and a root has just one square. [At least one root lies outside the history](ScriptSignSites.lean#L69). A single nonorigin input determines the multiplier. Agreement on that input [forces agreement on both legs](ScriptSignDouble.lean#L34) up to incidence rows.

**Where orthogonality matters.** The [cycle](OrderedCycle.lean#L35) is a label-preserving motion moving \(x\to y\to z\to t\to x\) with different incidence rows at \(x,z\), and fixing a nonorigin point \(w\). The [directed differences](OrderedReverse.lean#L52) \(x-z\) and \(y-t\) are both perpendicular to \(w\). Thus they belong to the same line in the recovered plane. The motion carries the first difference to the second and the second to the negative of the first. This forces a quarter-turn on that one line. A real rotation of the whole two-coordinate plane would lose the fixed nonorigin point.

[The resulting operator theorem](ScriptSignLaw.lean#L98) recovers \(i^\dagger=-i,\ i^2=-1\) and the same direction map \(v\mapsto iv\) for every product. With \(J=iI\) on homogeneous coordinates,
\[
 C_{iv}=JB_v,\qquad
 C_{iv_1}\cdots C_{iv_n}=J^n B_{v_1}\cdots B_{v_n}.
\]
In particular \(C_{iv}B_w=B_vC_{iw}\) and \(C_{iv}C_{iw}=-B_vB_w\). Conversely, [the two product identities](OrderedProducts.lean#L35) force an arbitrary direction map to be scalar multiplication by one phase. The [two orientations](OrderedPhase.lean#L61) are \(i\) and \(-i\). The induced action used on affine points multiplies the spatial coordinates by \(i\) and keeps the leading coordinate fixed. It preserves both signed comparisons, projective quadrance and spread. The [table criterion](ScriptSignLaw.lean#L75) survives a change of carrier that transports all three arguments of \(K\).

## Removing the radial uniqueness hypothesis

The [previous route](PositiveEntry.lean#L74) used `Repeat.Law` and `Range.Unique`. The [new proof](ScriptSignEntry.lean#L59) derives unit coverage, the history property, the cycle, the response everywhere and membership conclusions from **`Repeat.Law` alone**. Unit coverage classifies each point as interior, at the boundary or exterior relative to the unit. Radial uniqueness remains open along this route.

The technical issue was extracting a square root when a stream may converge to zero. [`script_sign_interval`](ScriptSignInterval.lean#L54) gives the exact interval \([0,0]\) for a zero numerator. For a positive sample \(a/d\), set \(w=ad\ell^2\) and \(r=\lfloor\sqrt w\rfloor\). The two endpoints \(r^2/(rd\ell)\) and \(w/(rd\ell)\) multiply to \(a/d\). If one lower endpoint exceeds another upper endpoint by at least \(\varepsilon\), [the products differ by at least \(\varepsilon^2\)](ScriptSignNear.lean#L30). Thus [`script_sign_index`, `script_sign_window` and `script_sign_sample`](ScriptSignStream.lean#L33) can resample at squared precision and alternate endpoints without deciding whether the limit is positive.

For a reported scalar fixed by the involution, \(N(x)=x^2\). Applying the [root construction](ScriptSignGraph.lean#L59) twice [gives \(q^4=x^2\)](ScriptSignArrive.lean#L31) with \(q\) fixed. Hence \(q^2=x\) or \(q^2=-x\), so one sign is represented as a norm. [Reciprocal edges and projection from flags](ScriptSignCoverFlag.lean#L28) give the result for every fixed scalar, yielding [unit coverage](ScriptSignCover.lean#L39).

## What remains open

`Repeat.Law` already requires a report for each point up to transport, local edge conditions, an orbital equation and a script on the shared table. Its scripts include an incident conjugate pair. The condition carries geometric information. No unconditional witness of that law is supplied here.

The [four closed examples](ScriptSignModels.lean#L32) delimit the inference.

* The constructed complex model realizes exact return, positive reproduction and the new history property. It fails `Repeat.Law` at the same marks and fails `Flow.ClosedTable`.
* The real example admits diagonal growth and fails the history property.
* The twisted example has positive reproduction on every entry, ordinary expansion, continued histories and radial uniqueness together. It fails the new history property and its verified bit.
* The fourth example has positive reproduction and the four-cycle together, yet also fails the new property.

The existence proof for the new condition therefore stands independently of the script argument. Selecting the full analytic CH²/CP² pair from primitive return alone, proving the original cubic is forced, and deriving an absolute unit of length remain open. The algebraic temperature response alone supplies no thermal trajectory.

## Verification

The [replay log](sign-replay.log), [audit](sign-audit.json), [term index](sign-closure.json) and [imports](sign-imports.json) cover a separate copy with 25 added modules, 92 added theorems and six added definitions. The combined 371 local modules contain 1,323 named theorems, five generated proofs and 87 explicit definitions. The elaborator loaded 4,844 modules without Mathlib.

The replay started with zero imports and zero trust. It checked 15,465 submitted declarations and 15,717 declarations including regenerated recursors. It rejected a corrupted proof. All local axiom lists are empty. The 88 new general proofs together use 6,755 declarations, excluding both field-model namespaces. The other four proofs construct examples.

| Proof | Dependencies including the proof |
|---|---:|
| Root construction | 863 |
| Unit coverage | 4,139 |
| Square roots | 3,484 |
| Linked history | 3,522 |
| Separation on both legs | 3,513 |
| General quadratic | 3,529 |
| Unmarked equivalence | 3,634 |
| Script conclusion | 6,591 |

For each of 11,663 proofs, the runner checks verified-bit membership, first-step membership and membership in all nonempty radially closed fixed states. It checks these on the constructed table, on the countable complex model and under `WholeComparison`. Recording an implication preserves its hypotheses. The check still uses Lean's kernel rules.

Full regeneration requires the pinned Lean 4.29.1 installation and sibling verification directories with upstream imports. [The historical index](BASIS.md) can be queried offline.

```sh
python3 -B run_sign.py --save
python3 -B sign_imports.py --save
python3 -B sign_inventory.py
python3 -B sign_closure.py --save
python3 -B sign_basis.py --save
```
