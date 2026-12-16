# A common origin and growth from the return trials

[Reduced input](ReturnMeetDatum.lean#L37) · [Recovery theorem](ReturnMeetTower.lean#L38) · [Statement inventory](meet-inventory.md) · [Input expansion and dependencies](meet-scopes.md) · [Replay log](meet-replay.log)

## Result

For a binary relation \(Q\), with the same labels, Lean proves

\[
  \mathrm{mt\_datum}(Q)\ \longleftrightarrow\ \mathrm{co\_datum}(Q)
  \ \longleftrightarrow\
  \exists e,K,\ \mathrm{rf\_solution}(Q,e,K,\mathrm{cs\_face\_other}(K)).
\]

The [marked equivalence](ReturnMeetDatum.lean#L55) preserves both marks, the column action and the actual displacement. The [equation at a fixed reference](ReturnMeetDatum.lean#L69) identifies both tables entry by entry. No model or table is supplied to the [tower theorem](ReturnMeetTower.lean#L38). It takes only the reduced input.

| Earlier test | Result here |
|---|---|
| Every direction intersects the reference axis | Removed. The proof finds one common point for **all** directions and proves it is the unique empty row. |
| Starting anywhere on the axis, some reachable point gains a comparison | Replaced by the local test that the displacement fixes no point on that axis. The first or second step already gains a positive comparison on a radial column. |
| Geometric arithmetic, phase and the response at 3/2 | The tower supplies these on the recovered chart. The two tables on the original labels agree with their chart values across the same bridge. |

## What the new input says

Write \(P(x,y)\) for \(\exists t,\ D(y,t)\land Q(x,t)\). The original incidence \(Q\) is symmetric and \(D\) is a simultaneous line motion. The witnesses \(e,o,D,M\) are existentially quantified. The following requirements on \(P\) hold together.

* \(P\) is symmetric. The displacement \(M\) is total and onto, carries \(o\) to \(e\), and preserves and reflects agreement on each live direction. In a step either the old point meets \(e\) or the new point meets the reference axis.
* For every \(x\) radial to \(e\), \(\neg M(x,x)\). Two labels are radial if they are equal or have no common positive neighbour.
* Every label can be moved into alignment with the reference by a comparison-preserving bridge. One bridge from a quiet point to \(e\) passes the return trials. A point is quiet for a direction if it misses every probe on that direction.
* Every simultaneous line motion also passes the trials. For each radial target other than \(o\), the trial supplies a paired motion, a walk to the target, and a column isolating it within the corresponding layer of successive quiet directions. The two paths \(U,H,U,H\) and \(U,U,H,H\) from one start must end at labels sharing a positive comparison. Here \(U\) is the motion under test and \(H\) is the first leg of the chosen pair.

The input expands to 18 project definitions, two structures and their constructors, plus 13 logical declarations. The previous expansion contained 20 project definitions. Neither of the auxiliary predicates used to analyze a stationary reference enters the input. The [expansion](meet-scopes.md) gives the expressions and both structure signatures.

## Why intersection follows

Only movement of \(e\), symmetry, the displacement condition and the transverse trials are needed [at this point](ReturnMeetOrigin.lean#L38). The proof has two main steps.

1. Suppose every radial target can be reached from \(e\) by a paired motion. If \(e\) hits its own direction, the [isolating contact](ReturnMeetPositive.lean#L143) conflicts with the possible quiet directions. If \(e\) misses its own direction, [transport of the isolated column](ReturnMeetTransport.lean#L53) forces preservation of a quiet class. The [resulting bound on neighbours](ReturnMeetMoveFew.lean#L95) contradicts coverage. Thus [the exception](ReturnMeetException.lean#L55) is radial and is fixed up to equal rows by every paired motion.
2. Suppose that exception has a contact. [The moving case](ReturnMeetException.lean#L78) excludes a reference moved by some paired motion. In the remaining case every direction has three possible readings. The displacement and its conjugates [supply cycles](ReturnMeetStillSupply.lean#L54) on these readings. A cycle cannot move every direction. Its first two images of the reference would both have to be on the reference axis and would give three distinct rows there. Two readings isolate the reference, so [one can vary either while fixing the other](ReturnMeetIndependent.lean#L85). This forces [exactly nine rows](ReturnMeetNine.lean#L46). Yet [the same rows occur in distinct pairs](ReturnMeetMate.lean#L122). The [finite contradiction](ReturnMeetOdd.lean#L39) removes two rows at a time, allowing repeated names of a row.

This yields \(P(o,t)\to\bot\) for every \(t\). Consequently \(o\) is radial to every direction. The [intersection proof](ReturnMeetOrigin.lean#L49) reaches 208 declarations, including 139 theorem proofs. It uses no native natural numbers, Boolean type, previous process, or eventual growth test.

## Why the local motion test matters

[The gain theorem](ReturnMeetGrowth.lean#L64) handles an arbitrary first step \(x\mapsto y\) on the reference axis. If \(y\) is live, it supplies a positive reading distinct from the starting one. If \(y=o\), the following step takes it to \(e\). A return to the starting reading in that case would force a [forbidden loop](ReturnMeetClean.lean). This part still needs only the selected transverse trials. The [full process](ReturnMeetDatum.lean#L79) then gives a new comparison within one or two steps of **any** time from **any** label. That comparison was absent throughout the previous history.

The [closed example](ReturnMeetExamples.lean#L57) explains why observing growth only at the origin loses information. On one relation an admissible calibration exists. At another reference on the same axis the displacement moves the reference, the origin history grows indefinitely and all the other tests pass. A different radial label freezes. No displacement can satisfy the full process at that second reference. This example concerns the marked criterion. It does not prove that every possible formulation of growth must mention an axis.

## Scope

[Finite recording](ReturnMeetTower.lean#L73) includes the recovered datum on both faces and the reduction rules. The verification preserves all hypotheses in recorded implications. Lean logic and type formation remain the underlying proof system. The broader tower uses induction and natural numbers even though the input and the reduction to the previous predicate use neither natural numbers nor Booleans.

[Two further examples](ReturnMeetExamples.lean#L36) retain the obstruction to the joint completion test and exhibit admissible models disagreeing on whether an interior pair can yield the doubled unit on the other face. The full analytic selection of CH²/CP² remains open. The input still contains its motion and return trials. Bare invariance and the existence of a state have not been proved to imply them.

## Verification

The 29 new modules contain 90 theorems and four definitions, all with empty axiom lists. In the [combined replay](meet-replay.log) the previous coherence and tower sources and these new modules contribute 183 theorem roots and 13 definitions. The kernel checked 10,370 submitted declarations including 7,947 theorem proofs and generated 105 additional recursors. It began at trust level zero with no imports and rejected a corrupted proof. The recording checks covered all 7,947 proofs. Two fresh runs reproduced the input, graph and log.

The full recovery theorem alone reaches 7,040 submitted declarations including 5,464 proofs. Neither concrete field models nor four-family classification enter its proof. Source elaboration uses compiled predecessors. Their transitive module imports include old family-search code. The checker rejects every declaration from that code in the actual dependency graph. Mathlib is absent both from the imports and from the replay. The graph also excludes proof holes, external axioms and quotient primitives.

The [historical ledger](prior/coherence-history.json) is a separate inventory inherited unchanged. It retains 4,908 of 7,343 older statements, leaving 2,435 outstanding. This reduction adds no historical credits.

Use `python3 -B check_intersection.py` to check hashes, the saved direct dependency graph and the statement inventory offline. In this workspace the pinned Lean 4.29.1 installation and compiled predecessors are available for a fresh run.

```sh
ulimit -s 65520
python3 -B replay_intersection.py
```

The archive contains the new sources, the two immediately preceding source inputs, the historical ledger, the combined input and audit, and both checkers. A fresh replay also needs the local Lean installation and predecessor modules on the supplied path. The audit's last column lists direct dependencies by name, so the offline check can reconstruct each scope independently.
