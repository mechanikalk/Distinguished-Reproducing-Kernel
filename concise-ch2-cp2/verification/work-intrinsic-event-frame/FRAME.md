# Recovering the two directions and testing the compact dual

[Main theorem](FrameSummary.lean#L31) · [All statements and dependencies](frame-propositions.md) · [Kernel report](frame-audit.json) · [Replay log](frame-replay.log)

A returning comparison table admits a spatial quarter-turn in any of the Hermitian presentations below. A scalar quarter-turn requires more. Lean separates the two possibilities by testing the same three relationships together and by an example satisfying the spatial test alone.

## Where the two adjoints occur

Write \(h(x,v)=x_1v_1^\dagger+x_2v_2^\dagger\). In homogeneous coordinates \((t,x)\) the two generators are
\[
 B_v(t,x)=(h(x,v),tv),\qquad C_v(t,x)=(-h(x,v),tv).
\]
The sign of the reference coordinate relative to the spatial coordinates matters. The [four adjoint identities](../work-intrinsic-product-cycle/CycleForms.lean#L19) give the following table.

| Generator | Positive form \(t s^\dagger+h(x,y)\) | Indefinite form \(t s^\dagger-h(x,y)\) |
|---|---|---|
| Hyperbolic boost \(B_v\) | Self-adjoint | Skew-adjoint |
| Compact rotation \(C_v\) | Skew-adjoint | Self-adjoint |

These are identities of generators on representatives. Both infinitesimal actions are skew for their own preserved forms. A finite motion has a separate adjoint test. For instance the [compact finite motion](FrameSquare.lean#L14) fixes the unused coordinate and squares to negation on the active block.

The proposed link between the two generators is \(C_{iv}=i B_v\) for **all** directions, with a single \(i^\dagger=-i\) and \(i^2=-1\). This preserves the order of mixed products and reverses the sign of the product of two compact generators relative to two boosts. See [full transport](GlueReturn.lean#L24). The spatial turn \(q(x_1,x_2)=(-x_2,x_1)\) also squares to negation. It cannot serve as a scalar on the whole plane, as [no_scalar_event](FrameSummary.lean#L70) proves for any generated expanding step under the hypotheses below.

## Starting point and scope

* \(K(x,y,z)\) says that comparison of \(x,y\) has label \(z\). The table is distinct from the family of transformations preserving its labels. The negative table \(L\) is reconstructed as `Dual (Links K) e false`.
* [ReturnsAt](../work-native-total-comparison/NativeTotalCompare.lean#L38) combines a [trial](../work-native-total-comparison/NativeTotalBasis.lean#L43) with agreement between the comparison and its specified reconstruction. The trial includes the constant row, origin, orbit, orientation and stable exchange of marks \(e,f\). These restrictions already specify two marked roles. The reconstruction encodes the cubic law.
* The native results on triangles, repeated comparisons and transfer between relations use no field model. For coordinates, take a [scalar field with involution](../work-field-witness/ClaudeField.lean#L10), including \(a=b\) or \(a\ne b\) for every pair, anisotropy for two norms and closure of sums of two norms. Let \(G\) be Hermitian on an arbitrary type of points with \(K(x,y,o)\iff G(x,y)=-1\). [RowSpan](FrameSpan.lean#L19) requires that for all \(x,y,a,b\) some \(w\) has \(G(w,z)=aG(x,z)+bG(y,z)\) for every \(z\). The point type needs no supplied vector operations, dimension, normalized basis or chosen coordinates.
* [Generated](FramePair.lean#L13) is used for the second coordinate argument. These are the only two new named definitions. Their use as hypotheses is explicit in the inventory.

The [equivalent earlier formulation](../work-intrinsic-return-energy/ReleaseReturn.lean#L54) breaks the return condition into four simultaneous obligations. These are expansion of the specified joint reconstruction, [contact on the axis](../work-intrinsic-return-energy/LocalSeed.lean#L44), [orientation](../work-native-orbit-return/NativeOrbitReturnLift.lean#L19) and [exchange](../work-native-orbit-return/NativeOrbitReturnProbe.lean#L20). Expansion of some other motion alone does not discharge those obligations.

## First proof using the marks

1. [Equality along a pencil](FramePencil.lean#L21) recovers equality of the corresponding scalar readings. Negation of a row realizes a [half-turn](FrameUnit.lean#L41). The old unit contact consequently gives \(G(e,e)=1\).
2. [Exchange and the common origin](FrameMarks.lean#L34) give \(G(f,f)=1\), \(G(e,f)=0\) and \(G(x,o)=0\). Matching both pencils recovers every row by
   \[
       G(x,y)=G(x,e)G(e,y)+G(x,f)G(f,y).
   \]
   [The map](FrameCoordinates.lean#L28) \(B(x)=(G(x,e),G(x,f))\) reaches every pair of scalars. Two points give the same pair exactly when they have the same incidence row. Thus the distinguishable rows fill a plane over this field. The two marked roles were present in the trial.
3. [Read the labels](FrameCoordinates.lean#L55) on the first axis. The compact output is \((1+G(x,y))^3\). The other output is \(1/(1-G(x,y))^3\) away from the pole. The [total chart convention](../work-intrinsic-product-cycle/CycleChart.lean#L29) returns zero at the pole. The domain of the metric is tracked separately.
4. The [recovered pairing and arithmetic](FrameArithmetic.lean#L59) read \(G\), addition, multiplication and involution. [Transfer](FrameReturn.lean#L50) carries the relations for addition, subtraction, multiplication, exponentiation, inverse, conjunction, disjunction, quadrance and spread across the coordinates, with the original domains and recursion.
5. Two such presentations of the **same marked table** determine a [bijection expressed as a relation](FrameUnique.lean#L30). It preserves all pairings, zero, one, addition, multiplication and involution. It is [unique among functional relations matching all pairing values](FrameUnique.lean#L64). This leaves open which tables occur.
6. [Rotate the recovered coordinates](FrameEvent.lean#L27) to obtain a total, onto relation on the original points. It preserves the determinant and both comparison tables and squares to row negation. It realizes the pair formula with \(u=f,v=e\). [Expansion](../work-intrinsic-return-energy/ReleaseReturn.lean#L23) here means that every inhabited finite batch retains all its old observations and gains a fresh output. It is a statement about finite observations, without a claim about a cosmological history.

## Second proof using a generated step

The [paper's pair formula](../../../v2/papers/no-free-parameters/notes/datum-to-compact-dual/selection.tex#L60) reads
\[
 G(qx,y)=G(x,v)G(u,y)-G(x,u)G(v,y)+\lambda G(x,y),\qquad
 \lambda=G(u,v)-G(v,u).
\]
Assume this formula and expansion of the comparison after applying \(q\) to both inputs. The latter gives preservation of the old zero entries. [Scaling one input](FramePair.lean#L41) recovers the entire pairing from those zeros. The formula gives skew-adjointness, so the square is row negation. [An isotropic point](FrameSpan.lean#L36) must have zero row, since the contrary constructs a prohibited self-contact. The generating anchor therefore has nonzero squared length \(\rho=G(u,u)\).

If \(\lambda\ne0\), [all rows collapse to one direction](FrameLine.lean#L22). Then two different neighbours of a live point would have indistinguishable rows, contradicting [return](FramePlane.lean#L19). This forces \(\lambda=0\) and \(G(qu,u)=0\), and
\[
 \rho G(x,y)=G(x,u)G(u,y)+G(x,qu)G(qu,y).
\]
[The resulting basis](FrameReturn.lean#L26) has coordinates \(c(G(x,u),G(x,qu))\) with \(\rho cc^\dagger=1\). They cover the entire plane and \(q\) acts by a determinant-preserving quarter-turn. This argument shares the intrinsic unit proof with the first one. It uses neither the marked expansion nor an initial normalization of \(u\). Neither argument uses a classification of four families.

## What simultaneous preservation forces without a field

Take `ReturnsAt K e f o`. Through every point different from the origin, [a triangle of zero comparisons exists](FrameNativeTriangle.lean#L24). Write \(R(x,u)\) when \(x=u\) or there is no \(z\) with both \(K(x,z,o)\) and \(K(u,z,o)\). The candidate test \(C(x,u)\) requires \(x,u\ne o\), \(R(x,u)\) and
\[
 \exists a,b,\quad K(u,x,a)\ \land\ L(u,x,b)\ \land\ L(a,b,o).
\]
The [nested comparison](FrameNativePole.lean#L59) says that the pairing read in one order and the pairing read in the other order add to zero. On the ray this tests [skew-adjointness of the multiplier](FrameNativeScale.lean#L35). It does not presuppose an equal diagonal.

For a proposed relation \(M\), retain \(C(x,u)\) when every pair of old zero edges \(xy,xz\) has images \(uv,uw\), with \(M(y,v)\), \(M(z,w)\), and the same two images preserving \(yz\) whenever it too was a zero edge. Call the resulting relation \(\Phi(M)\). Define \(S\) to consist of the candidates sharing an old diagonal label, so that \(\exists d,\ K(x,x,d)\land K(u,u,d)\).

[One simultaneous update](FrameNativeFixed.lean#L25) proves pointwise
\[
 \Phi(R)=\Phi(C)=\Phi(S)=S,\qquad
 S(x,u)\iff\exists M,\ M\subseteq\Phi(M)\ \land\ M(x,u).
\]
The proof constructs an old triangle through the point, then uses [one consistent image of that triangle](FrameNativeTest.lean#L47) to recover the diagonal. [Each surviving cell extends](FrameNativeReturn.lean#L80) to a total, onto relation preserving both tables. Its square is intrinsic negation, its fourth power is equality of rows, and its adjoint is its negative.

The **greatest** fixed relation can be empty. Having an image at any prescribed live point is equivalent to [CentreRoots](../work-intrinsic-centre/CentreBase.lean#L24), which says that every central involution has a central square root on rows. Under the presentation above it is [equivalent](FrameSelection.lean#L33) to a scalar \(i^\dagger=-i,\ i^2=-1\). A field with identity involution [cannot pass](FrameSelection.lean#L87).

### A second comparison of the entire table

For an onto relation \(D\) with \(D(o,o)\), fill the two input positions independently and retain the original labels,
\[
 T(x,y,z)\iff\exists a,b,\ D(x,a)\land D(y,b)\land K(a,b,z).
\]
If \(T\) itself passes `WholeComparison`, [the relation is total](FrameImages.lean#L19) and its images for one input all agree on the same row. The first mark and origin are recovered and [every image of the first mark has its old diagonal](FrameImages.lean#L53). The proof allows \(T\) to offer its own marks. It assumes neither equality of the tables nor preservation of the diagonal. Adding the radial and nested tests at that mark gives [exactly the possible phase images](FrameRerun.lean#L41). The extension may use another relation away from that mark.

In the field model there is also a [visibility test](FrameDiagonal.lean#L89) for a relation that already continues each edge individually. At a single live input, ask that each proposed image be visible at the scale set by each other image there. This is equivalent to joint continuation throughout the relation. It needs no supplied old temperature or old diagonal. It holds vacuously for the empty relation.

### A finite test on the two geometries

Let \(E=(1,0,0)\) and take the [boost](../work-intrinsic-product-cycle/CycleFinite.lean#L12) \(H=H(5/3,4/3)\) on the first two homogeneous coordinates. It is positive-form self-adjoint and preserves the indefinite form and its cube. The [second comparison with the marked test](FrameSelection.lean#L70) is possible precisely when a compact cubic comparison-preserving \(U\) exists with
\[
 k_+(UE,E)=0,\qquad U^2 E=-E,\qquad HU E=UH E.
\]
Here \(k_+\) is the cube of the positive Hermitian form. Commutation is required only at \(E\). The [necessity proof](FrameSquare.lean#L62) uses just three transported comparisons, on \((E,E),(HE,E),(HE,UE)\). Writing \(UE=(0,x,y)\), the first two force \(y=0\) and \(xx^\dagger=1\). The last gives \((x^3)^\dagger=-x^3\), so [the cube itself supplies the phase](FrameBoost.lean#L79). The converse constructs a compact motion commuting with every boost along this axis. No choice of cube root is needed. Existence of the simultaneous test remains a separate mathematical question.

## Two closed examples and the remaining selection problem

| Result | Generated spatial turn, determinant, both tables, finite expansion, reproduction | Central root |
|---|---|---|
| [Constructed complex model](FrameExamples.lean#L89) | Yes | Yes, with two orientations at each live point |
| [Twisted model](FrameExamples.lean#L68) | Yes | No, despite an individual candidate at every live point |

The second model also has `Range.Unique` and `History.Continues`. Its absence of a scalar phase rules out deriving that phase from **that conjunction**. The old [counterexample for individual edges](GlueModels.lean#L41) explains how different images of the same point can pass separate tests.

It remains to derive the marked return conditions and any required scalar presentation from the proposed primitive datum, and to explain why the joint signed test has a surviving cell. A nonempty table does not by itself ensure a nonempty relation of phase images. Selecting a skew square root also leaves completeness and selection of the full analytic \(\mathrm{CH}^2/\mathrm{CP}^2\) pair open.

## Verification and scope of the audit

The [inventory](frame-propositions.md) gives the elaborated statements, hypotheses, source locations and transitive local dependencies for this package. Its 196 Lean files contain 748 named theorems and 29 definitions. The 36 new files contribute 140 theorems and two definitions. The audit also accounts for Lean-generated helpers.

* The [import inventory](frame-imports.json) lists all 4,844 modules loaded during elaboration. None is Mathlib.
* The [runner](run_frame.py) checks 787 local declarations and their dependencies. The [empty-environment kernel replay](frame-audit.json) verified 11,066 proofs among 15,051 declarations at trust level zero, with zero imported modules in that environment. It rejected a deliberately corrupted proof. No proof depends on an axiom, including propositional extensionality, classical choice or quotient soundness. The replay also rejects quotient primitives, unsafe declarations and partial declarations.
* The 62 new native proofs use 3,915 declarations with both field-model namespaces excluded. The marked coordinates, unit and scalar alignment together use 2,973 declarations. The pair argument uses 3,005. The runner checks that the marked result does not use pair generation and that the generated result does not use the marked coordinate expansion. Both proofs share the underlying return theory.
* [Two membership passes](frame-replay.log) cover each replayed proof on the constructed table, the constructed complex model and universally under whole comparison. The [recording rule](../work-intrinsic-comparison-range/RangeReturn.lean#L40) consumes a proof of the proposition, including any hypotheses in its statement. Membership leaves those hypotheses intact. This check does not prove the soundness of the Lean kernel from the datum.

The archive supplies the local Lean sources, inventories and replay scripts. Elaboration uses the separate checkout's pinned predecessor modules and Lean 4.29.1. The combined replay reads the local source files directly and does not need compiled copies of those files. Run the following in this folder.

```sh
python3 -B frame_imports.py
python3 -B run_frame.py --inventory
python3 -B run_frame.py --save
python3 -B frame_inventory.py
```
