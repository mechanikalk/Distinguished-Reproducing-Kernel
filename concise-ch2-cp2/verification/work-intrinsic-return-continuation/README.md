# Two readings and one infinite history

[Closed example](ReturnNextInfiniteEntry.lean#L37) · [Recovery from two tables](ReturnNextEcho.lean#L72) · [Growth theorem](ReturnNextBridge.lean#L73) · [Counterexample](ReturnNextEntry.lean#L75) · [All new statements](next-inventory.md)

## What follows from preserving the two comparisons?

Write \(K(x,y)\) for the compact output and \(L(x,y)\) for its hyperbolic partner. These are ternary relations in Lean. On a returning chart, \(L\) is [constructed from the recovered incidence relation](ReturnNextBridge.lean#L39).

The new test takes **two output labels** \(x,y\), from either table, possibly from different cells. Look for **one pair of points** \(a,b\) and read that pair in both orders in either table. Call its outputs \(u,v\). Require
\[
 K(x,y)\in\{K(u,v),K(v,u)\},\qquad
 L(x,y)\in\{L(u,v),L(v,u)\}.
\]
The test allows each table to choose its order independently. It is [unchanged when the tables are exchanged](ReturnNextLaw.lean#L44). The [two definitions](next-inputs.md) of the test use only table entries and logic. This count concerns the test alone.

The [unmarked equivalence](ReturnNextBridge.lean#L49) is

```lean
cl_datum K ↔ ∃ L e f o, Partners K L e f o ∧ nx_return K L
```
The partner condition supplies the existing geometry. The return test supplies a relation between old outputs and one new pair. With the partner condition available, [one anchor suffices](ReturnNextEntry.lean#L40). Only the symmetric inputs through that live anchor need to be compared with its diagonal.

### Why two readings work

For the underlying scalar pairing \(z\), the two values are \((1+z)^3\) and the totalized reciprocal of \((1-z)^3\). At zero the totalized reciprocal has value zero. [Undoing the reciprocal](ReturnNextMagnitudes.lean#L36) handles that case. Taking norms then permits cancellation of the cubic on **fixed magnitudes**. No injectivity of cubing on arbitrary scalars is used.

Set \(P=N(1+z)\), \(M=N(1-z)\), \(r=z+z^\dagger\) and \(n=zz^\dagger\). [Distributing the two products](ReturnNextBalance.lean#L60) gives
\[
 M+r=1+n,\qquad (1+n)+r=P .
\]
The [midpoint calculation](ReturnNextBalance.lean#L36) uniquely determines the trace \(r\) and norm \(n\), since two is nonzero. [Equal sums and products](ReturnNextRoots.lean#L36) determine the unordered pair \(\{z,z^\dagger\}\). For fixed \(z\) even this ambiguity [vanishes](ReturnNextProbes.lean#L58).

Consequently, agreement on both tables, even with independent choices of order, recovers [all incidence probes in a common order](ReturnNextProbes.lean#L39). The two tables also have [the same pairs of reversed outputs](ReturnNextOutputs.lean#L61), though the underlying points can differ. This is why the choice of table for generating \(u,v\) can be left open.

### Another test using only the compact table

For a mutual output \(d=K(x,e)=K(e,x)\) the [single-column rule](ReturnNextCubicRule.lean#L38) matches \(K(s,t)=K(d,e)\) for reversed outputs \(s,t\) through the reference \(e\). It repeats that match after a common paired motion carrying \(e\) to \(d\) advances the first argument of each comparison. For live \(d\ne e\) the [repeated reading](ReturnNextCubicUnique.lean#L38) forces \(s^2=d\). This gives [the same return law](ReturnNextBridge.lean#L60) without a diagonal match.

The [unadvanced match](ReturnNextCubicEntry.lean#L38) alone forces the global direction product laws. An incorrect square reading would give a [nontrivial cube root of unity](ReturnNextCubicTwist.lean#L37) of norm one distinct from its conjugate. Whether the unadvanced match forces full growth in the presence of such roots remains open.

## From one comparison to growth

A [weak step](ReturnNextStage.lean#L40) from \(S\) to \(T\) retains \(S\) and every output of either table on \(S\). For each two such labels it requires a witnessing pair in \(T\) whose two reversed outputs also belong to \(T\). It asks for the two comparisons above. The tables are fixed during the history. Equality of the two readings is checked in those tables. Their values need not already be members of the new state. No distinctness, finite size of \(T\), bound, or assignment of fresh rows is required in this definition.

* For any paired chart, **existence** of such a successor for every nonempty finite input is [equivalent to the table test](ReturnNextBridge.lean#L66). The proof in one direction uses just four old points. The other direction [constructs a finite extension](ReturnNextFinite.lean#L65) that also satisfies the earlier strict rule with a bound and fresh rows. It uses finite induction without a carrier enumeration. An individual weak transition can be stationary.
* [One exhaustive history](ReturnNextStage.lean#L73) of weak steps implies the test. Four endpoints for two old outputs eventually occur together. This direction needs neither a chart nor a countable presentation.
* In a countable presentation with an enumeration and a right inverse, [the converse](ReturnNextBridge.lean#L85) produces a single infinite sequence of finite states. From **each** nonempty finite initial state, [the construction](ReturnNextRun.lean#L58) gives both step conditions simultaneously. It uses a [least valid finite assignment code](ReturnNextInfiniteStep.lean#L39), a [finite enlargement](ReturnNextPrepare.lean#L65) for the reciprocal labels, and one scheduled point per step. Every finite batch is eventually present forever. The enumeration determines a schedule. Its uniqueness from the datum has not been proved.
* The [closed model](ReturnNextInfiniteEntry.lean#L37) discharges the enumeration using the existing countable complex model. It starts with a symmetric two-point state. At each step a row distinct from every old row and old output row writes the same two opposite orientations, in one order or the other. Both orientations remain in the state.

The [strengthening theorem](ReturnNextBridge.lean#L73) gives the ordered product identities and the thermal response with exponents \(3,2\). For the paired boost \(B\) and compact rotation \(C\), the preceding proof then gives the self-adjoint product \(B^2\) and skew-adjoint product \(CB\) on both forms, with \((CB)^2=-B^4\).

### Boundary of the result

The key open implication is from preserving old relations and producing new ones to **reproducing two output labels via a single edge read in both orders**. The [counterexample](ReturnNextEntry.lean#L75) has a paired chart, ordinary expansion, the two product identities and the decay threshold. It admits no exhaustive history of weak dual steps. An exhaustive history with the comparison property is therefore a substantive condition. The results do not establish uniqueness of a complete complex realization, an absolute physical unit or a cosmological energy cycle.

The [fold theorem](ReturnNextEntry.lean#L56) records both versions of the test, its reconstruction and the readback law at every finite depth. Recording still requires a proof. This is a statement inside Lean's type theory.

## Evidence and open historical targets

* The [inventory](next-inventory.md) lists 66 theorems and eleven definitions across 26 modules. All 77 have empty axiom lists. The 75 general results reach 4,510 declarations including 3,403 proofs. Only the closed example and the counterexample use the model packages.
* The [dependency report](next-audit.json) tracks the two-table recovery and equality of output pairs under `readings` (2,882 declarations), the elementary direction from histories and exchange of the tables under `weak` (95 declarations) and the infinite construction under `chain` (4,193 declarations). The elementary direction has no dependence on a chart or the former strict extension criterion. The proof of the two readings uses a partner chart and no growth law.
* Two fresh runs including one in a clean directory produced the same [combined input](next-input.txt), [kernel log](next-replay.log) and report. Each replay started with an empty environment at trust level zero and checked 6,390 submitted declarations including 4,753 proofs, plus 90 generated recursors. Each rejected a corrupted proof and checked the recording of submitted proofs. The counts cover the dependencies reached by these new roots.
* The intrinsic closure contains no Mathlib, Drk, opaque declaration, quotient primitive, placeholder, `Classical.choice`, `propext` or `Quot.sound`. Independent replay checks the proof terms in Lean's kernel. Its success does not remove the ambient type theory.
* A [separate historical comparison](legacy/README.md) reduces 119 arithmetic helpers to one of their product tests at a common universe. At the listed instances, 24 retained premises suffice for 153 helpers plus eight arithmetic statements and two search statements. The 24 are still assumptions of this implication. The separate historical replay includes selected Mathlib, Drk and Batteries declarations, quotient primitives and opaque definitions.
* The [historical inventory](next-history.json) retains 4,908 of 7,343 statements. The remaining 2,435 include helpers. No new unconditional historical credit is assigned for the reductions.

## Verification

Check the saved evidence and file hashes from the extracted package with

```sh
python3 -B check_next.py
```

For a fresh intrinsic check and the separate historical replay on this installation, run

```sh
ulimit -s 65520
python3 -B replay_next.py
python3 -B legacy/replay_legacy.py
```

The [previous archive](ReturnSym.zip) is pinned by SHA-256. The offline check uses included sources and evidence. Fresh elaboration requires Lean 4.29.1 in [lean.sh](lean.sh), previously compiled modules at the locations in [lean_path.txt](lean_path.txt) and, for the historical comparison only, compiled historical libraries. Compiled objects are external.
