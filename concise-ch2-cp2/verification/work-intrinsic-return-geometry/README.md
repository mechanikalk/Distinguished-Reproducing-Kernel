# Two adjoint measurements from an incidence relation

[Closed existence](ReturnGeoEntry.lean#L106) · [Recovery from the relation](ReturnGeoEntry.lean#L37) · [All statements](geo-inventory.md) · [Input definitions](geo-inputs.md)

## Where the two operators occur

Use homogeneous coordinates \((t,x)\), with \(x\) a pair of recovered scalars. Write \(h(x,y)=x_1y_1^\dagger+x_2y_2^\dagger\) and \(H_\pm((t,x),(s,y))=ts^\dagger\pm h(x,y)\). The involution and arithmetic are those on scalar codes in the recovered chart. Equality of codes means equality of their represented values. The [sign classification](ReturnGeoEntry.lean#L37) applies to every nonzero direction \(v\).

| Generator | Positive form \(H_+\) | Indefinite form \(H_-\) |
|---|---|---|
| Hyperbolic boost \(B_v(t,x)=(h(x,v),tv)\) | Self-adjoint | Skew-adjoint |
| Compact rotation \(C_v(t,x)=(-h(x,v),tv)\) | Skew-adjoint | Self-adjoint |

Each is skew-adjoint for its own geometry. Both sign patterns also make sense over real scalars. The new test examines their **product**.

For either form the [adjoint identity](ReturnGeoMixed.lean#L44) gives
\[
  (C_uB_v)^*=-B_vC_u.
\]
Fix \(U=(1,0)\), \(z=(0,U)\), \(w=(0,0,1)\), and \(A=C_uB_U\). Take just the two [measurements](ReturnGeoMixed.lean#L74)
\[
  H_+(Az,y)=-H_+(z,Ay) \quad (y=z,w).
\]
Lean proves the following consequences on every chart satisfying `ReturnsAt`.

1. These two values [force and are forced by](ReturnGeoDirection.lean#L87) \(u=(a,0)\) with \(a^\dagger=-a\). Reversing the product converts the readings into the two spatial components of \(C_u B_U z=B_U C_u z\). The scalar condition gives commutation everywhere and the [full skew law for both forms](ReturnGeoDirection.lean#L73).
2. A **nonzero** \(u\) passes exactly when [some scalar moves under the involution](ReturnGeoPhase.lean#L65). A moved scalar \(b\) gives \(a=b-b^\dagger\). If the involution fixes every scalar, the only passing direction is zero. This argument uses no square-root or normalization test.
3. Adding the single reading \((C_u^2 z)_1=-(B_U^2 z)_1\), where subscript 1 is the first spatial component, gives an [existence equivalence](ReturnGeoPhase.lean#L83) with one map \(d\) satisfying both ordered identities for every \(v,w\),
   \[
      C_{d(v)}B_w=B_v C_{d(w)},\qquad C_{d(v)}C_{d(w)}=-B_v B_w.
   \]
   The [same phase](ReturnGeoPhase.lean#L101) gives \(d(v)=iv\) everywhere, \(i^\dagger=-i\), and \(i^2=-1\). There are exactly two orientations. For each \(v\), \(C_{d(v)}B_v\) is skew-adjoint on both forms.

The [recovery theorem](ReturnGeoEntry.lean#L37) starts from the binary tests below and supplies the product laws, the nonzero readings and the phase. It uses the earlier return construction. The new equivalences explain what the readings detect. They do not derive the product laws from the sign table alone. The [closed theorem](ReturnGeoEntry.lean#L106) supplies an example with both operators, a moved scalar and both product identities without any hypotheses. It uses the constructed model. The names CH² and CP² describe the intended complex realization of these algebraic actions. Selection of a complete complex field, a unique analytic space or a cosmological length scale remains open.

## What the binary tests require

The [unmarked input](ReturnGeoDatum.lean#L36) quantifies over two distinct reference names \(e,o\). It tests one binary incidence relation \(Q\). A row means \(Q(x,\cdot)\), and several names may denote the same row. A point is radial to \(e\) if it equals \(e\) or shares no neighbor with \(e\). It is quiet if it contacts no radial point. The following four conditions apply together.

* **Symmetry** requires \(Q(x,y)\Rightarrow Q(y,x)\).
* A [parallel shift](ReturnGeoShift.lean#L37) takes a neighbor of \(e\) to \(o\) and \(o\) to \(e\). It preserves a common contact for each live quiet point. On each shift edge the input touches \(e\) or the output touches its axis.
* An [axis walk](ReturnGeoWalk.lean#L48) advances a single point from \(e\) using one paired motion. The quiet layer advances once per step after the first. Each radial target other than \(o\) must be reached in its returning layer. Its motion passes the crossing test below.
* For every point some total, onto incidence-preserving relation sends it to a row aligned with \(e\) and passes the same crossing test with its two components equal.

For a proposed action \((D,T)\) and each paired motion \((M,N)\), the [crossing test](ReturnGeoWalk.lean#L36) requires one original edge \(Q(e,x)\) with \(e\xrightarrow{M}y\xrightarrow{D}v\), \(x\xrightarrow{T}w\xrightarrow{N}t\) and \(Q(v,t)\). The witness may depend on the motion. No equality of the composites is assumed.

[Agreement at one row](ReturnGeoFaithful.lean#L87) determines a paired action on all rows. The crossed edge then gives [global commutation](ReturnGeoCommute.lean#L38) for the tested paired motion and [all probe comparisons](ReturnGeoCross.lean#L53) for a tested turn. A [second point](ReturnGeoLift.lean#L38) can follow the walk with synchronized outcomes, which recovers the earlier two-target condition. The [shift alternative](ReturnGeoShift.lean#L42) supplies the contact information previously carried by turn preimages. The argument [derives isolation](ReturnGeoShift.lean#L74) before reconstructing the chart. The [marked equivalence](ReturnGeoDatum.lean#L40) proves the converse, and the [unmarked equivalence](ReturnGeoDatum.lean#L65) recovers the table and its original incidence relation. The [recording theorem](ReturnGeoEntry.lean#L72) records the input, recovery equivalence and recording rule at every finite depth. Recording a proposition uses its proof.

Two counterexamples check why the conditions are simultaneous.

* [Twenty-five points](ReturnGeoIndependence.lean#L44) satisfy the other tests and have a unique isolated point and a moving reference. The parallel shift is impossible.
* [Changing the nonunit columns](ReturnGeoDirectedExample.lean#L85) in the constructed model retains all the other tests, distinct rows, no loops, unique isolation, strict growth and an infinite matching. Incidence becomes asymmetric at \((1,0),(1,1)\).

The tests still require justification from any weaker formulation of exact reproduction. The current input has 14 project definitions and two structures, compared with 15 definitions and one structure in the previous input. The substantive change is recovering a second trajectory, commutation and the turn addresses. Counting definitions alone would miss that change.

## Audit and scope

* All [130 theorems and 18 definitions](geo-inventory.md) in 25 modules have empty axiom lists. Five new definitions enter the input. The remaining definitions describe the two readings or construct examples. The [full input](geo-inputs.md) reaches 32 declarations including 14 core logical declarations. Inequality of the two reference names accounts for Lean's `Ne`.
* Outside the eight roots involving concrete field models, the [general results](geo-audit.json) reach 5,354 declarations including 4,059 proofs. Reconstructing turns reaches 114 declarations including 55 proofs. Recovering synchronized walks and isolation reaches 166 including 94 proofs. The latter uses the elementary `dc_parallel_row` lemma about parallel relations. Neither step uses the scalar chart, the model or a temperature law.
* Two independent replays produced identical [input](geo-input.txt), [logs](geo-replay.log) and [reports](geo-audit.json). A fresh Lean kernel with zero imports and trust level zero checked 15,091 submitted declarations including 11,180 proofs, plus 250 generated recursors. Each run rejected a corrupted proof. The replay also checked proof recording for all 11,180 submitted proofs.
* The proof closure uses no Mathlib, Drk, quotient primitive, opaque declaration, placeholder, `Classical.choice`, `propext` or `Quot.sound`. The replay relies on Lean's type theory and kernel. Empty axiom lists do not turn conditional statements into unconditional ones. The [historical inventory](geo-history.json) still has 4,908 of 7,343 original statements retained or recovered, with 2,435 remaining including helpers. These new results receive no credit toward historical statements of a different type.

## Rechecking

For the saved evidence, extract the archive and run this in the extracted directory.

```sh
python3 -B check_geo.py
```

A fresh proof replay requires the local Lean 4.29.1 toolchain in [lean.sh](lean.sh) and the compiled parent modules listed in [lean_path.txt](lean_path.txt). These are used for elaboration. The kernel checks the collected declarations separately in an empty environment. The package includes the pinned [parent archive](ReturnRigid.zip) and the proof sources. It omits compiled objects.

```sh
ulimit -s 65520
python3 -B replay_geo.py
```
