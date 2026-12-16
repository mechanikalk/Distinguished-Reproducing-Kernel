# What simultaneous return forces

[Main theorem](ReturnExtSolution.lean#L38) · [Difference between the two conditions](ReturnExtIndependent.lean#L80) · [Closed witness](ReturnExtEntry.lean#L38) · [Two counterexamples](ReturnExtModels.lean) · [Input definitions](ext-inputs.md) · [Inventory](ext-inventory.md)

## The result

There are two processes. One follows directions without incidence contact. The other advances a motion which acts the same way on both arguments of a comparison. A single graph supplies both processes.

| Requirement on a returning chart | Exact consequence |
|---|---|
| The two returns can occur at independently chosen stages | Every point has a temperature response at ratio \(3/2\) |
| Both returns occur at the same stage | The first condition holds and a normalized compact quarter-turn exists |

These are equivalences. The [difference theorem](ReturnExtIndependent.lean#L80) identifies exactly what synchronization adds. There is no prescribed period in [the synchronized input](ReturnExtSync.lean#L39). In particular the input contains no scalar field, chosen phase, square root or temperature. A simultaneous return always has a realization in two steps. The proof allows later returns too.

In the homogeneous coordinates of the resulting chart write \(B_v\) for a boost generator and \(C_v\) for a compact generator. At the marked spatial vector \(z=(0,U)\), \(U=(1,0)\), put \(A=C_u C_U\), \(S=B_U^2\). The quarter-turn test is that the spatial components of \(A^2z\) and \(S^2z\) are opposite. The preceding package proves this is equivalent to \(u=(i,0)\), \(i^\dagger=-i,\ i^2=-1\) in the recovered scalar equality. Its operator theorem then gives
\[
 S_v=B_v^2,\qquad A_v=C_{iv}C_v,\qquad
 S_v^\dagger=S_v,\quad A_v^\dagger=-A_v,\quad
 S_v A_v=A_v S_v,\quad A_v^2=-S_v^2
\]
for both forms. The signs of the individual generators still depend on the form. The involution moves \(i\), so trivial scalar conjugation is excluded. The orientation \(i\) versus \(-i\) remains free before an oriented reading.

## The two tests on incidence

A paired motion \(U,V\) is total and onto on both legs. Each point stays along its direction. Whenever \(U(x,z)\) and \(V(b,w)\), incidence of \(x,b\) agrees with incidence of \(z,w\). A **common motion** \(D\) has the same relation on both legs. These are correspondences on point names, so the formulation also covers multiple names for one row.

For an arrow \(x\mapsto y\), [the single-step meeting](ReturnExtMeet.lean#L40) asks for a paired motion \(U,V\) and common motion \(D\) with
\[
 x\xrightarrow{U}z\xleftarrow{V}b\xrightarrow{D}y .
\]
The double-step version replaces the last arrow with \(b\xrightarrow{D}t\xrightarrow{D}y\) using the same \(D\). The [local-to-global theorem](ReturnExtSpread.lean#L39) promotes a meeting on one live arrow per motion to a common decomposition for both legs on the entire table. The endpoint names are preserved literally. [Uniqueness](ReturnExtRigid.lean#L57) holds up to agreement of rows for the norm part and the total common motion. There is no uniqueness claim for the individual witnesses \(U,V\) or the square root of the common motion.

At the unit, the two arrows that meet force \(b=zz^\dagger\). If the target is \(a\), one common step gives \(a=db\) with \(dd^\dagger=1\), hence \(b^2=aa^\dagger\). The [converse](ReturnExtDivide.lean) constructs this unitary quotient from a positive root. Treating the silent point separately gives [the temperature equivalence](ReturnExtRound.lean#L39) on the entire chart. The numerical ratio enters through the previously proved relation between represented roots and the cubic response.

On a common arrow the only possible norm factor is the unit. Repeating a single motion therefore [forces common square roots](ReturnExtRound.lean) everywhere. A [second proof of the return law](ReturnExtLaw.lean#L60) uses composition, reversal and preservation of observations. Its dependency closure is checked separately from the thermal calculation.

## Starting with the original graph

The [binary input](ReturnExtSync.lean#L78) uses the existing base `ir_base Q e o` and the synchronized recurrence. The base requires symmetry, an isolated point, a specified parallel displacement, the ability to move points into alignment by turns, and a constructive contact alternative. These are genuine conditions on the graph. The argument does not derive them from nonemptiness.

For each radial target other than the isolated point the [reading rule](ReturnExtRead.lean#L42) uses the meeting above. It has to reproduce the same target in every paired frame. Only the common motion advances while the meeting legs stay fixed. At the same time the initial set of points without contact on the marked axis advances by taking the corresponding set from every live point in the preceding layer. At return the layer includes the unit and lies along the marked direction.

1. The first reading recovers exact names on the axis. A [separated chart](ReturnExtNames.lean#L78) can then be constructed without identifying arbitrary point names by fiat.
2. A live transverse direction is present at every odd step. Alignment at return excludes it. The [parity argument](ReturnExtParity.lean) constructs an actual common half-motion on the even branch. [Extracting the meeting](ReturnExtExtract.lean#L57) precedes the construction of the scalar chart.
3. The [independent returns](ReturnExtOne.lean#L59) already supply the temperature response on a separated chart. On that same chart synchronization is equivalent to existence of the compact quarter-turn. The [solution](ReturnExtSolution.lean#L38) carries every output label of both tables through one incidence correspondence and supplies the intrinsic arithmetic and point logic.
4. On the original graph, [feedback](ReturnExtFeedback.lean#L37) reproduces the incidence relation, both tables, the synchronized rule and the quadrance and spread readings. [Growth](ReturnExtFeedback.lean#L49) preserves comparisons between old points and produces an output outside the old generated set at every stage. [Recording](ReturnExtFeedback.lean#L60) includes the input, the recovery equivalences, and the rule for reading back records at every finite depth. A record contains a proof of its proposition. The recording operation cannot discharge a missing premise by itself.

## Three closed checks

* The [constructed real example](ReturnExtModels.lean#L37) has all the thermal responses and even the two-class property for symmetric tables. It passes the independent test and fails synchronization. It has no normalized compact quarter-turn.
* The [other expanding example](ReturnExtModels.lean#L59) has the quarter-turn, common-motion growth, strict expansion, continuing histories and the decay criterion \(j<i\). The \(3/2\) response at the unit fails. It already fails the independent test.
* The [positive example](ReturnExtEntry.lean#L38) begins with redundant point names. It has synchronized return, strict growth with retained comparisons, exact rebuilding, both label comparisons, and a separated chart satisfying the arithmetic, logic, temperature and quarter-turn conclusions. It uses an existing constructed model.

The argument makes no exhaustive family classification. It establishes a criterion for the algebraic charts in the development. Completeness of the scalar field, uniqueness of the analytic CH²/CP² space and an absolute physical length are open. Lean's underlying type theory remains in use.

## Checks and outstanding propositions

* The [input inventory](ext-inputs.md) expands both input predicates through 17 project definitions and the constructor of the parallel-motion relation. No arithmetic on the points or iteration index is supplied. Of the nine definitions in this package only `ex_sync` and `ex_readout` enter that input. The other seven are auxiliary predicates or comparison tests.
* The [intrinsic replay](ext-replay.log) checks 82 theorem roots and nine definition roots in 28 modules. All 91 have empty axiom lists. The transitive closure of the 88 general declarations comprises 5,194 declarations including 3,951 theorems and contains no field model. Three closed examples are audited separately from that general closure.
* Two fresh runs, including a clean source copy, gave byte-identical [combined input](ext-input.txt), [log](ext-replay.log) and [audit](ext-audit.json). Each submitted 15,005 declarations, including 11,122 proofs, and regenerated 250 recursors for a total of 15,255 declarations in an initially empty kernel at trust level zero. A corrupted proof was rejected. Recording checks cover all 11,122 proofs. The intrinsic closure includes no Mathlib, Drk, opaque declarations, quotient primitives, placeholders, `Classical.choice`, `propext` or `Quot.sound`.
* The separate closure of [ex_force](ReturnExtExtract.lean#L57) has 170 declarations, including 90 theorems. The checker excludes the starting chart, the returning table, scalar spine, temperature response, operator product laws and full return predicate from that calculation. It also checks that the two-step law and rigidity proof avoid the temperature response and that the one-step thermal equivalence avoids the synchronization criterion.
* The [historical inventory](ext-history.json) remains at 4,908 of 7,343 statements. The 2,435 unresolved entries comprise 2,271 with dependencies in their types, 153 filtered helpers, nine open repairs and two search statements. The following comparisons use selected historical Mathlib and Drk declarations. Neither adds unconditional credit.

The [logical comparison](legacy/README.md) reduces a conjunction of 163 historical propositions to eleven original simplification statements, double negation elimination and laws about equality of each object with itself. It does not establish these remaining conditions.

The [proof-search comparison](types/README.md) identifies five historical completeness statements with the existence of a representing point on a recovered axis for specific proof-checker patterns. For true closed supported inputs uniqueness and double-negated existence are proved. A positive witness remains open. A separate kernel checks all 43 contact declarations with empty axiom lists. The broader comparison still uses quotient soundness and propositional extensionality for 21 historical signatures.

### Rechecking

Run the offline check against the saved evidence and manifest after extracting the archive.

```sh
python3 -B check_ext.py
```

Fresh kernel checks on this installation use the following commands.

```sh
ulimit -s 65520
python3 -B replay_ext.py
python3 -B legacy/replay_legacy.py
python3 -B types/replay.py --replay
```

The [preceding package](ReturnMid.zip) is pinned by SHA-256. Fresh elaboration uses the local Lean 4.29.1 installation in [lean.sh](lean.sh) and compiled objects in [lean_path.txt](lean_path.txt). The historical checks additionally require compiled objects from the historical workspace. The offline check uses only the included evidence and Python's standard library.
