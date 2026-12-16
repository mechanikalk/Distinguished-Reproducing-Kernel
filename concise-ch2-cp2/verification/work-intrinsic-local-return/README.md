# Two adjoint signs from local incidence and finite expansion

[Closed witness](LocalWitness.lean#L50) · [Four input conditions](LocalFinite.lean#L107) · [All statements](local-inventory.md) · [All input definitions](local-basis.md) · [Kernel log](local-replay.log) · [Historical inventory](local-history.json)

## Where the signs occur

The CH² and CP² descriptions use a common homogeneous coordinate space. Write \(h\) for the recovered spatial Hermitian form, linear in its first argument. The two ambient forms and the corresponding generators are

\[
\begin{aligned}
P((t,x),(s,y)) &= ts^*+h(x,y),&
B_v(t,x)&=(h(x,v),tv),\\
N((t,x),(s,y)) &= ts^*-h(x,y),&
C_w(t,x)&=(-h(x,w),tw).
\end{aligned}
\]

| Generator | Positive form \(P\) associated with CP² | Indefinite form \(N\) associated with CH² |
|---|---|---|
| Hyperbolic boost \(B_v\) | Self-adjoint | Skew-adjoint |
| Compact generator \(C_{iv}\) | Skew-adjoint | Self-adjoint |

[The sign theorem](LocalOperators.lean#L51) gives both directions of each sign test for all nonzero \(v\). Each generator is skew-adjoint for the form of its own geometry. The distinction between a self-adjoint boost and a skew-adjoint compact generator uses the **same positive form** for both. The identities here concern homogeneous coordinates and equality of recovered codes. No analytic manifold or operator exponential is used.

One phase \(i\) works in every direction. It satisfies \(i^*=-i\), \(i^2=-1\) and \(C_{iv}=iB_v\). Every Hermitian perpendicular to \(v\) remains perpendicular to \(iv\), the norms agree, and \(h(v,iv)\) has zero symmetric part but is nonzero. This excludes identity scalar adjunction. In particular the proof does more than produce a rotation of two real axes.

[The closed theorem](LocalWitness.lean#L50) constructs a table, a phase and the two generators on the recovered unit direction. Their images of the base are distinct and both are nonzero. It verifies all four adjoint equations, \(CB=BC\) and \(C^2=-B^2\) for this paired direction, with no field or table hypothesis. The construction uses the pinned earlier model. The derivation for an arbitrary table does not use that model.

## Products in either order

For an ordered product \(W=G_1\cdots G_n\), let \(W^{\mathrm{rev}}=G_n\cdots G_1\). Each letter is either \(B_v\) or \(C_{iv}\) with its own direction \(v\). Let \(b\) count boosts and \(c\) count compact letters. [The reversal law](LocalWords.lean#L51) and [the phase law](LocalWords.lean#L82) give

\[
\begin{aligned}
P(Wx,y)&=(-1)^c P(x,W^{\mathrm{rev}}y),\\
N(Wx,y)&=(-1)^b N(x,W^{\mathrm{rev}}y),\\
Wx &= i^c B_{v_1}\cdots B_{v_n}x .
\end{aligned}
\]

Lean implements each parity by toggling a Boolean and accumulates the phase by multiplication. These statements include the empty product. The adjoint reverses order. Taking out the phase preserves order. For example \(C_{iv}B_w\) contributes a minus on both forms and moves across the pairing as \(B_w C_{iv}\) with that sign. No permutation invariance of products in different directions follows.

## What has to be true of the table

The data are a point type \(X\), three marks \(e,f,o\), and a possibly partial relation \(K(x,y,z)\) saying that the comparison of \(x,y\) has label \(z\). The incidence relation \(Q=\mathrm{Links}(K)\) uses the table and its constant rows. The four conditions in [lg_input](LocalFinite.lean#L107) act together.

1. **Expansion.** For every finite nonempty batch of names, the next batch of names and comparison outputs is finite. The reconstructed response preserves all readings on the old batch and agrees on a fresh diagonal output. The response is the specific saturated joint reading computed from \(K,e,f,o\).
2. **Repetition.** For each point aligned with \(e\), either it equals \(o\) or there is an intermediate point \(z\) for which the possible endpoints of \(e\to z\to y\) are exactly that one point. Both steps use the same first leg of a linked pair preserving comparison labels. [The endpoint test](LocalRepeat.lean#L37) includes existence and uniqueness across all choices with that intermediate point.
3. **Orientation near \(e\).** Each neighbor of \(e\) can be moved into alignment by a relation preserving paired probe tests. [The test](LocalScan.lean#L36) ranges only over these neighbors.
4. **Reflection near \(e\).** For \(Q(e,x)\) and \(Q(x,z)\), one can find an incident pair with the readings of the two marks exchanged. The reflected pair can depend on the edge. [Only this one neighborhood](LocalReflectionOne.lean#L35) has to be tested.

[The main equivalence](LocalFinite.lean#L111) identifies these four conditions exactly with `ReturnsAt K e f o ∧ script_sign_history K`. The history requires every nonempty finite collection of linked pairs to admit a fresh linked pair whose two legs each repeat twice to realize the corresponding leg of the same earlier pair. [Forgetting the marks](LocalFinite.lean#L131) gives whole comparison plus this history. [The geometry theorem](LocalOperators.lean#L106) recovers the original incidence basis, both comparison tables, their simultaneous reproduction, the relational temperature bound, nondecay at the threshold and arbitrarily late responses in the specified sequence.

### How a missing incidence is recovered

[Before using finiteness](LocalExpansion.lean#L61), the row and local tests can supply a slide with \(x\to o\to e\) and a double negation of \(K(x,e,o)\). The first comparison is the obstacle. The proof never assumes that an arbitrary double negation gives a witness.

* Form the successor batch of \(\{e,x\}\). Both old names differ from \(o\). Every new output is radial. Axis coverage separates each radial output into \(o\) or a partner of \(e\), which cannot equal \(o\).
* [Search this finite batch](LocalFinite.lean#L50) for \(o\). Failure would contradict the double negation. Thus there is an actual cell with label \(o\) among the four possible input pairs.
* [Exclude the diagonal at \(x\)](LocalFinite.lean#L36). Each remaining case supplies incidence at \(e\) using the constant row of \(o\). From this one incidence the proof obtains the global orientation and exchange tests and the full return.

This proves [a smaller test](LocalFinite.lean#L89) for tables with exact reproduction, two distinct points and one occupied cell in every row. Only successor batches of pairs containing \(e\) need to be finite. Alternatively [one occupied column](LocalColumn.lean#L77) suffices in place of those row and finiteness tests. For a [function](LocalEntry.lean#L44) an occupied column follows by evaluation. In the primary four conditions, expansion supplies all the required occupancy and nontriviality.

### Limits

[A singleton](LocalNull.lean#L37) with all comparisons true satisfies exact reproduction and the three geometric tests, yet has no return. It fails expansion. [A second model](LocalEntry.lean#L87) has exact return, expansion, asymmetry, local orientation and reflection but fails repetition and lacks the ordered cycle. Ordinary growth alone therefore cannot supply this particular repetition rule. [The positive model](LocalEntry.lean#L75) satisfies all four conditions while failing the distinct, stronger `Repeat.Law` used in earlier completion arguments.

The geometric tests still have to be justified from a more primitive datum if that is to be the sole input. The results leave open analytic completeness, uniqueness of the scalar field and uniqueness of CH²/CP² among all geometries. They give no physical length scale or cosmological evolution.

## Proof and assumption audit

The primary branch contains **78 theorems and seven definitions** across 18 modules. The [inventory](local-inventory.md) links each statement to its source. [Expanding the input](local-basis.md) yields 54 definitions, four structures with their constructors and 14 core logical declarations. The four conditions are mathematical hypotheses on a table. Empty axiom lists do not make those conditions automatic.

* All 85 declarations report empty axiom lists. Excluding the three results using earlier field models (`lg_exists`, `lg_gap` and `lg_witness`), the dependency closure contains 4,738 declarations including 3,572 proofs. The [machine report](local-audit.json) includes the signatures, source imports, actual proof owners and the model-independent dependency list.
* Lean 4.29.1 replayed 14,547 submitted declarations including 10,771 proofs from an empty environment at trust level zero. It generated 253 additional recursors, compared declaration types, universe parameters and values, and rejected a corrupted proof. The replay includes the models and recording support. The main source import graph contains no Mathlib or Drk. The elaborator loads older family modules through the parent library. All 37 modules on the [exclusion list](forbidden.txt), including the four-family search, are absent from the actual proof dependencies.
* The [log](local-replay.log) records membership checks on all 10,771 proofs in the constructed table, the countable complex model and universally under whole comparison. The universal check includes arbitrary finite depths. [The recovery rules](LocalEntry.lean#L52), the input conditions and their consequences can themselves be written and recovered to any finite depth. Recording uses the proved statement with any hypotheses intact. This check presupposes Lean's logic and kernel.

## Earlier theorem names

The [historical inventory](local-history.json) reconciles 7,343 distinct names from the pinned earlier reports. Of these, **4,772** have a checked proof free of declared axioms. The total includes conditional theorems, generated helpers and repeated statements under different names. The counts describe names and are separate from the kernel replay sizes.

| Scope | Names |
|---|---:|
| Earlier primary, energy and legacy checks | 4,625 |
| Prior exact replacements | 35 |
| [New helper replacements](helpers/helpers-index.md) | 112 |
| Statement types with axiom dependencies | 2,416 |
| [Remaining generated helpers](helpers/README.md) | 153 |
| [Remaining proof-search principles](search/README.md) | 2 |

For the 112 replacements, Lean checked the original names, types and universe levels. The remaining 153 helpers conclude equalities of propositions whose two sides did not pass Lean's definitional equality test. Other proof strategies remain open. For the two completeness statements, the new supplement gives a bounded proof search and an equivalent restricted radial-limit criterion on a returning model. The criterion remains unproved. Both supplements use historical library terms including Mathlib and Drk. Neither supplement is imported by the main branch.

## Rechecking

Extract the archive and run the portable evidence check in its directory.

```sh
python3 -B check_local.py
```

For fresh kernel checks in the original verification workspace, with Lean 4.29.1 and the earlier compiled modules available, run

```sh
ulimit -s 65520
python3 -B replay_local.py
python3 -B helpers/replay_helpers.py
python3 -B search/replay_search.py
```

The main script combines the local sources, imports the pinned parent entry point for elaboration and replays the collected declarations in an empty kernel environment. The portable check compares the combined input, archived records, inventories and checksums without running Lean. The package includes the [pinned parent archive](MotionFrame.zip). Compiled libraries and the Lean installation remain in the workspace.
