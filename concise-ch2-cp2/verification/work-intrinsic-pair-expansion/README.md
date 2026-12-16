# Adjoint signs and the square of each generator

[Operator theorem](PairOperators.lean#L52) · [Squared actions](PairSquares.lean#L70) · [Closed example](PairEntry.lean#L73) · [All statements](pair-inventory.md) · [Input definitions](pair-basis.md) · [Kernel log](pair-replay.log)

## Which geometry carries which sign?

Fix a nonzero spatial direction \(v\) in the recovered two-coordinate space and write \(h\) for its Hermitian form, linear in the first argument. For a time coordinate \(t\) and spatial coordinates \(x\), the recovered generators on homogeneous coordinates are

\[
 B_v(t,x)=(h(x,v),tv),\qquad
 C_w(t,x)=(-h(x,w),tw).
\]

A single phase \(i\) works in all directions. Put \(B=B_v\) and \(C=C_{iv}\). The two ambient forms give the following signs.

| Form | Hyperbolic boost \(B\) | Compact generator \(C\) | Both squares |
|---|---|---|---|
| \(P((t,x),(s,y))=ts^*+h(x,y)\), positive, CP² | Self-adjoint | Skew-adjoint | Self-adjoint |
| \(N((t,x),(s,y))=ts^*-h(x,y)\), indefinite, CH² | Skew-adjoint | Self-adjoint | Self-adjoint |

With \(P\) fixed, the self-adjoint generator is the boost and the skew-adjoint one is compact. With each generator tested on its own form, both are skew-adjoint. [Two transfers](PairSquares.lean#L50) give self-adjoint squares on either form. The compact-dual relation fixes their relative sign,

\[
 C=iB,\qquad C^2=-B^2.
\]

At the base point \((1,0,0)\), the first coordinates of \(B^2\) and \(C^2\) are \(h(v,v)\) and \(-h(v,v)\). They are nonzero and distinct. These are algebraic identities for recovered codes. The proof uses neither analytic operator exponentials nor manifold classification.

## How the phase is read from the table

Write \(K(x,y)=d\) for a cell of the ternary relation. The [return conditions](PairAxis.lean#L79) give totality and unique values. They supply a [symmetric pair](PairCell.lean#L51) with

\[
 x\ne e,\qquad K(x,e)=K(e,x)=d,\qquad K(d,e)=o .
\]

Here \(e\) and \(o\) play the roles of unit and zero. Call such a label \(d\) a pole. The [additional table test](PairSymmetric.lean#L37) asks that whenever \(K(x,y)=K(y,x)=d\), there be a pair \(a,b\) with

\[
 s=K(a,b),\qquad t=K(b,a),\qquad K(s,t)=K(d,e),\qquad
 x=y\ \Longrightarrow\ a=b.
\]

At the pole, \(K(s,t)=o\) forces orthogonality. The [two-output theorem](PairPhase.lean#L84) gives \(s\ne t,\ s^*=t,\ st=1,\ s+t=0\). All possible first outputs at this pole are exactly \(s\) and \(t\). In scalar notation these are the two orientations \(i,-i\) with \(i^*=-i\) and \(i^2=-1\). Scalar adjunction therefore cannot be the identity. A [rule depending only on the old output](PairSymmetric.lean#L59) would give the same new name in both orders, contradicting the nonzero diagonal. The test does not choose between the orientations.

The [product classification](PairPhase.lean#L69) works in both directions. The simultaneous identities

\[
 C_{Dv}B_w=B_v C_{Dw},\qquad C_{Dv} C_{Dw}=-B_v B_w
\]

hold for all directions precisely when \(D\) acts by multiplication by one phase read at the pole. [Each such witness](PairOperators.lean#L52) gives the signs in the table above. For a finite product, taking the adjoint reverses the order. The sign on \(P\) counts compact factors modulo two and the sign on \(N\) counts boost factors. Replacing compact factors by phased boosts preserves their order.

## What is required of the datum?

The [input](PairSymmetric.lean#L68) concerns a table and three marks \(e,f,o\). It has five simultaneous tests.

1. The recovered table, including the specified motions, agrees with the original on every cell. This is the existing `OrbitEquation` with its joint reading and stopping rules.
2. For every aligned name other than \(o\), [one linked motion](PairAxis.lean#L37) sends the entire incidence profile of \(e\) to that single name.
3. Every neighbor of \(e\) can be moved to an aligned point by a motion preserving the coupled probes.
4. [One coupled motion](PairReflectCross.lean#L38) takes a common neighbor of both marks to a common neighbor and takes \(e\) to a point with no link to any partner of \(e\). It need not specify the images of both marks in advance.
5. Symmetric pairs pass the table test above, including its diagonal clause.

The first four tests are equivalent to `ReturnsAt`. With the fifth, the result is [equivalent to the previous local input](PairSymmetric.lean#L80). Thus the earlier repetition and neighborhood reflection requirements, and expansion, are consequences in this presentation. [Quantifying over the marks](PairSymmetric.lean#L83) yields whole comparison and the existing history condition for linked motions. The five tests remain mathematical conditions on an arbitrary proposed table. [Expanding them](pair-basis.md) exposes 52 definitions, four structures with their constructors and 14 logical declarations.

### Growth and the limits of the reduction

On a returning table the symmetric test [suffices for all cells](PairSymmetric.lean#L41). For every old label \(d\) one can [construct a witness](PairRoots.lean#L64) satisfying \(s^2=d\). The proof does not cancel the cubic on arbitrary comparisons.

[Finite growth](PairGrowth.lean#L37) is an equivalent formulation. Start with any nonempty finite set of emitted labels excluding \(o,e\). One old label admits a comparison of reversed outputs whose first output is a fresh label, again outside \(o,e\). This works both for arbitrary labels and for diagonal labels with diagonal witnesses. The [diagonal construction](PairDiagonal.lean#L50) gives strict descent \(e<s<d\) in the recovered norm order. The [reproduction theorem](PairOperators.lean#L105) also gives preservation of old cells under expansion, both kernels, the response bound and arbitrarily large response indices. These facts leave the physical interpretation, a length standard and a cosmological cycle open.

Two checked examples delimit what is forced.

* [Ordinary expansion](PairEntry.lean#L106) can hold together with return and asymmetric comparisons while the symmetric test and this stronger growth rule fail.
* [Doubling the transverse mark](PairEntry.lean#L121) on the same table preserves the other four tests and both forms of growth, yet loses the coupled motion and normalized return. This concerns a specified second mark. It leaves open recovering a suitable mark from other data.

The [closed model](PairEntry.lean#L73) proves existence with no field premise. The construction uses an earlier explicit model. The general theorems work with a table alone subject to their displayed conditions. A nontrivial skew scalar excludes the real model with identity adjunction. Uniqueness of the full complex field, analytic completeness, selection of the CH²/CP² geometry from bare reproduction and uniqueness of the entire solution remain open.

## Kernel audit and recording

The [statement inventory](pair-inventory.md) covers 64 theorems and six definitions across 17 modules. All 70 axiom lists are empty. The [machine report](pair-audit.json) gives every submitted signature, source modules, axiom checks, the input dependency set and the general proof dependencies.

* The general results use 4,770 declarations including 3,597 proofs. This count removes the four model-dependent roots `px_gap`, `pp_model_gap`, `pp_scale_gap` and `pp_existence`. Neither the general theorems nor the models depend on a four-family classification. The larger import graph used by Lean for elaboration includes older family modules. All 37 [excluded modules](forbidden.txt) are absent from the actual proof dependencies. Mathlib and Drk are absent from both the primary imports and the primary proof dependencies.
* Lean 4.29.1 submitted 14,619 declarations including 10,829 proofs for replay in an empty environment at trust level zero. It regenerated 253 additional recursors, checked types, values and universe parameters and rejected a corrupted proof. This includes models and recording support. The [log](pair-replay.log) records the checks for every proof in the replay.
* [Finite-depth recording](PairEntry.lean#L51) includes the five inputs, their recovery rules, the growth equivalence and the readback law. The universal membership checks apply under whole comparison. Recording a conditional theorem preserves its hypotheses. Recording proofs still uses Lean's logic and kernel. This audit establishes independence from declared axioms within the tested kernel fragment. It leaves the foundational status of the kernel itself open.

## Historical proof inventory

The [partition by original name](pair-history.json) reconciles 7,343 historical theorem names. **4,805 have checked proofs with empty axiom lists and 2,538 remain open.** Counts include conditional results, generated helpers and overlapping statements. They are separate from replay sizes.

| Status | Names |
|---|---:|
| Previously proved in the [pinned parent](LocalReturn.zip) | 4,772 |
| Proved during the [first type repair](types/README.md) | 15 |
| Proved during the [decoder repair](decoder/README.md) | 18 |
| Type repaired, proof still open | 48 |
| Type dependencies still unresolved | 2,335 |
| Other generated helper proofs still open | 153 |
| Unrestricted completeness theorems still open | 2 |

The [first index](types/types-index.md) covers 42 types. The [decoder index](decoder/decoder-index.md) covers another 39 after all 32 termination proofs were replaced. In each replay the computational bodies are preserved. The 48 statement-only entries have no proof credited. A quotient primitive occurs on existing dependency paths for 2,334 of the 2,335 unresolved types. This is a property of the current expressions, and does not establish a necessity result.

The [completeness supplement](scope/README.md) proves the two schemas on a guarded fragment. It reduces the unrestricted case to finding a threshold for a nondecreasing finite arithmetic test given that the test cannot stay false forever. That final step remains open. The three historical supplements use some Mathlib, Drk and Batteries declarations. The main development imports none of these supplements.

## Verification

After extracting `PairExpansion.zip`, run the offline evidence check in the extracted directory.

```sh
python3 -B check_pair.py
```

The checker reconstructs the submitted sources, validates the inventories, checks the parent digest and verifies the saved replay evidence and manifest. For new kernel runs on the original machine with the installed Lean toolchain and compiled parent libraries, run

```sh
ulimit -s 65520
python3 -B replay_pair.py
python3 -B types/replay_types.py
python3 -B decoder/replay_decoder.py
python3 -B scope/replay_scope.py
```

The [combined Lean input](pair-input.txt) imports the previous two entry modules for elaboration. The replay script checks the new kernel against the saved output. The archive includes the pinned parent source archive and the evidence files. The installed toolchain and compiled libraries remain in the workspace.
