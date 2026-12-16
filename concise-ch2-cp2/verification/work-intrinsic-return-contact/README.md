# Which adjoint belongs to which geometry?

[One spatial reading](ReturnContactPure.lean#L47) · [Operator classification](ReturnContactSignClassify.lean#L46) · [Product test](ReturnContactSignTrace.lean#L78) · [Phase uniqueness](ReturnContactOrientation.lean#L59) · [Local input](ReturnContactMarked.lean#L39) · [Recovery](ReturnContactSolution.lean#L37) · [Closed example](ReturnContactEntry.lean#L51)

## The distinction

There are two answers, depending on whether we compare individual generators or their products. In the first calculation the form matters. In the second, the origins of the factors distinguish the two products.

Use \(h(x,y)=x_1y_1^\dagger+x_2y_2^\dagger\) and \(H_\pm((t,x),(s,y))=ts^\dagger\pm h(x,y)\) on the recovered chart. \(H_+\) is the compact form and \(H_-\) is the hyperbolic form. All scalar identities are in the equality of represented values.

| Operator | Compact \(H_+\) | Hyperbolic \(H_-\) |
|---|---|---|
| Boost \(B_v(t,x)=(h(x,v),tv)\) | Self-adjoint | Skew-adjoint |
| Rotation \(C_v(t,x)=(-h(x,v),tv)\) | Skew-adjoint | Self-adjoint |
| Hyperbolic product \(S_v=B_v^2\) | Self-adjoint | Self-adjoint |
| Compact product \(A_v=C_{iv}C_v\) | Skew-adjoint | Skew-adjoint |

The last two rows use the earlier theorem `mi_operators` in the [pinned development](ReturnExt.zip). The compact product uses a phase \(i^\dagger=-i,\ i^2=-1\). The same theorem gives \(S_v A_v=A_v S_v\) and \(A_v^2=-S_v^2\).

## A single comparison forces both product laws

Fix a hyperbolic direction \(v\) in a returning chart. Take **any** compact direction \(w\) and put
\[
 S=B_v^2,\qquad A=C_w C_v .
\]
Choose one input \(x=(t,u)\) with \(h(u,v)\ne0\). The [test](ReturnContactProbe.lean#L47) compares just the spatial components after two applications of each product. Denote spatial projection by \(\pi\).

\[
 \boxed{\pi A^2 x=-\pi S^2 x}
\]

[Lean proves the equivalence](ReturnContactPure.lean#L47) of this one vector equality with the following laws on the entire chart, for the **same** \(v,w\). For both forms, \(S^*=S\) and \(A^*=-A\). Also \(AS=SA\) and \(A^2=-S^2\). The time component of the test input is free. There is no assumed adjoint sign, normalization or nonzero requirement on \(w\).

Here is the [calculation](ReturnContactProbe.lean#L56). Write \(n=h(u,v)\), \(\ell=h(nv,v)\), and \(m=h(nw,v)\). The reading is \(mw=-\ell v\). Since \(n\ne0\) and the recovered form is anisotropic, \(\ell\ne0\), which forces \(m\ne0\). Thus \(w=iv\) for some scalar \(i\). Now \(m=i\ell\), so \(i^2=-1\). The recovered involution gives \(i^\dagger=-i\). [Cancellation](ReturnContactOrientation.lean#L47) gives uniqueness for this ordered pair.

For example, take \(u=v=(1,0)\) and \(w=(a,b)\). Then \(n=\ell=1\), \(m=a\), and the measured equality becomes
\[
 (a^2,ab)=(-1,0).
\]
It forces \(a^2=-1\) and \(b=0\). With \(u=(0,1)\) instead, both measured vectors vanish for every \(w\).

The nonzero comparison is testable. At \(u=v\ne0\) it follows from anisotropy. At \(h(u,v)=0\), [every \(w\) passes](ReturnContactMeasure.lean#L82), so this reading alone cannot select a phase there.

[Existence of a passing \(w\)](ReturnContactMeasure.lean#L49) at any detectable input is equivalent to the joint operator test below. [One phase then works at all inputs and in all directions](ReturnContactMeasure.lean#L71). [The full local criterion](ReturnContactMeasure.lean#L63) on a returning chart is equivalent to the existence of such a \(w\) together with the temperature response at every point.

## Inferring both generator types

1. Start with any total correspondence on triples of scalar codes. [The readings](ReturnContactSign.lean#L52) use three columns for \(H_+\), each tested against **every** input and output, and six individual readings for \(H_-\). The signs for the two forms can be chosen independently. The spatial displacement of the time basis vector must be nonzero. No function or linearity law is supplied.
2. [One crossed reading](ReturnContactSign.lean#L90) forces opposite signs. The other readings [determine the entire correspondence](ReturnContactSignForce.lean#L46) up to equality of the represented triples. [The converse and full adjoint laws](ReturnContactSignDual.lean#L45) also hold. At fixed displacement there are just [two possibilities](ReturnContactSignDual.lean#L94), related by the reflection \((t,x)\mapsto(t,-x)\) on the input.
3. Take two such correspondences \(D,T\) with independently measured nonzero displacements \(v,w\). Put \(q=D(1,0,0)\) and let \(\pi\) keep the two spatial entries. The joint test reads
   \[
   \pi TDq=\pi DTq,\qquad \pi T^2q=-\pi D^2q .
   \]
   The Lean statement uses explicit witnesses for these applications. If the types coincide, the square test [forces a sum of two norms to vanish](ReturnContactSignPair.lean#L46), contradicting nonzero displacement. Thus there must be one boost and one rotation. Their order is free. Together the readings give \(w=iv\) with \(i^\dagger=-i\) and \(i^2=-1\).
4. The [oriented extension](ReturnContactOrientation.lean#L59) is unique. Contracting \(iv=jv\) with \(v\) cancels \(h(v,v)\). Consequently every direction map \(d\) satisfying the two global product identities below and agreeing with the measurement \(d(v)=w\) agrees with \(x\mapsto ix\) everywhere.
   \[
   C_{d(x)}B_y=B_x C_{d(y)},\qquad C_{d(x)}C_{d(y)}=-B_x B_y .
   \]
   The observed pair fixes the sign of \(i\). Without the reading, both conjugate orientations remain possible.

[Existence of such a pair](ReturnContactSignTrace.lean#L115) is equivalent on a returning chart to the existing four-cycle test with a live fixed point and a distinct halfway row. The [recovery proof](ReturnContactSolution.lean#L37) constructs this pair from the incidence criterion. Neither operator nor any signs enter that criterion.

## What the real model tests

On a chart satisfying `ReturnsAt`, [the equivalence](ReturnContactBalance.lean#L61) is
\[
 \text{local return criterion}\quad\Longleftrightarrow\quad
 \text{temperature response at }3/2\text{ for every point}
 \ \land\ \text{existence of the joint pair}.
\]

* The [constructed real model](ReturnContactModels.lean#L36) has both individual generator types and the required temperature response. It fails the joint test. [Any scalar involution fixing every element](ReturnContactBalance.lean#L73) rules out the joint pair.
* A [second model](ReturnContactModels.lean#L54) has the joint pair, expansion and continuing histories. It fails the temperature test at the mark.

There is no enumeration of families here. These algebraic conclusions do not establish completeness of the complex field, uniqueness of analytic CH²/CP², or a physical unit of length.

## Local returns and global synchronization

The [input definitions](contact-inputs.md) describe one binary incidence relation \(Q\) with distinct marks \(e,o\). A point \(a\) is radial to \(e\) if it equals \(e\) or has no neighbor in common with \(e\). A point is quiet relative to \(e\) when it has no contact with any point radial to \(e\). Alignment allows a second name for the same row. The conditions are simultaneous.

* Incidence is symmetric. One parallel displacement sends a neighbor of \(e\) to \(o\), then \(o\) to \(e\). It preserves one incident edge for each contacted quiet point. On every displacement arrow the source meets \(e\) or the target meets its radial axis. This constructive contact alternative is still an input.
* A paired motion \(U,V\) preserves the direction of each endpoint, acts totally and onto, and preserves and reflects incidence when \(U\) acts on the first argument and \(V\) on the second. A common motion \(D\) acts the same way on both.
* [Each radial target](ReturnContactPath.lean#L36) other than \(o\) has a meeting \(e\xrightarrow{U} z \xleftarrow{V} b \xrightarrow{D^n} a\). The first layer is the set of quiet points relative to \(e\). Each further step forms the union of the quiet sets of live members of the preceding layer. At the target's own stage \(n\), the layer contains \(a\) and lies radially along \(a\). The run starts with one application of \(D\). It has no external numerical counter.
* Each point can be moved into alignment with \(e\) by a total, onto incidence correspondence. Both this turn and the composite meeting motion must pass the earlier crossed-edge test. For each paired frame, one edge from \(e\) survives the two orders of application on opposite endpoints. The edge may vary with the frame.

The [isolation proof](ReturnContactOrigin.lean#L90) uses only one angular return, access to the axis, pinning of live axial names, the shift, the turns and quietness of \(o\). If every paired motion fixed the mark, the identity motion would suffice for every axial walk. That reduces the exceptional case to the earlier stationary obstruction. The [contact alternative](ReturnContactRead.lean#L65) supplies quietness of \(o\).

The [frame rule](ReturnContactRead.lean#L36) follows by comparing two images with a shared neighbor. [Parity](ReturnContactEven.lean#L36) excludes an odd run separately at each target. There is no need to assume a common period. The [global result](ReturnContactMarked.lean#L62) gives a single two-step schedule for the entire axis, exact readings in every paired frame and a parallel translation at every point. [The converse](ReturnContactMarked.lean#L43) shows equivalence with the previous marked criterion. This is a reformulation with fewer global requirements. Derivation of the surviving local tests from a more primitive description of exact reproduction remains open.

[Rebuilding](ReturnContactEntry.lean#L37) preserves the local criterion, both comparison tables, quadrance and spread. [Closed existence](ReturnContactEntry.lean#L51) includes repeated names, strict growth, retained comparisons and a record of recovery at every finite stage. Recording uses the proof of the proposition. Membership alone does not remove Lean's underlying inference rules.

## Audit and limits

[All new intrinsic statements](contact-inventory.md) · [Dependency signatures](contact-audit.json) · [Combined source](contact-input.txt) · [Kernel log](contact-replay.log) · [Historical ledger](contact-history.json)

* Two runs, one in a clean source copy using the pinned parent installation, gave byte-identical combined source, log and audit. The 23 intrinsic modules introduce 56 theorems and seven definitions. All 63 have empty axiom lists. Only `ct_input` and `ct_paths` enter the incidence criterion, which reaches 16 project definitions, two structures with constructors, and 14 core logical declarations.
* The general closure has 5,480 declarations, including 4,185 theorems, with no field model. The two-step extraction alone reaches 87 declarations and the frame and turn proofs reach 123. Neither uses a chart or temperature response. The operator classification, duality, cycle, orientation and spatial comparison checks together reach 3,406 declarations and use the returning chart without invoking the temperature response or the new incidence criterion.
* Including the three closed examples, the checker submitted 15,312 declarations with 11,380 proofs and regenerated 250 recursors in an initially empty kernel at trust level zero. It checked 15,562 declarations, rejected a deliberately corrupted proof and checked the recording rules for all 11,380 proofs. The intrinsic closure contains no Mathlib, Drk, opaque declarations, quotient primitives, placeholders, `propext`, `Classical.choice` or `Quot.sound`. The underlying Lean type theory and kernel remain in use.
* The historical ledger still retains 4,908 of 7,343 original statements. The remaining 2,435 include 2,271 with dependencies in their types, 153 filtered helpers, nine open repairs and two search statements. The separate historical comparisons use selected Mathlib and Drk declarations. No new unconditional credit is assigned.

The [logical supplement](legacy/README.md) reduces the 163-statement conjunction to nine of the original helpers, double negation elimination, self-equality conditions, two anchor equalities and a constant-predicate rule for proof arguments. One further reduction is conditional on uniform self-equality. The calculations preserve the original universe levels.

The [search supplement](types/README.md) constructs accepted proofs for a larger grammar, including unguarded univariate polynomial comparisons under bounded universal quantifiers. The five unrestricted statements still require a finite growth bound for the remaining sparse tests. The larger type comparison still uses `propext` and `Quot.sound`. Those comparisons are separate from the intrinsic kernel replay.

## Verification

The archive includes the [preceding package](ReturnExt.zip) pinned by SHA-256. The offline check uses the saved evidence and the Python standard library.

```sh
python3 -B check_contact.py
```

Fresh checks use the local Lean 4.29.1 installation in [lean.sh](lean.sh) and compiled objects in [lean_path.txt](lean_path.txt). The last two also need the historical workspace.

```sh
ulimit -s 65520
python3 -B replay_contact.py
python3 -B legacy/replay_legacy.py
python3 -B types/replay.py --replay
```
