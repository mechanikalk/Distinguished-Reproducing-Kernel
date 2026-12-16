# Return at one comparison

[Standalone datum](ReturnSingleInput.lean#L8) · [Previous input equivalence](ReturnSingleLiteral.lean#L54) · [One-cell criterion](ReturnSingleCell.lean#L48) · [Full recovery](ReturnSingleTower.lean#L37) · [Proof scopes](scopes.md)

This is a separate successor to the entry-return development. The [new frame](ReturnSingleFrame.lean#L39) and [old frame](ReturnSingleReduced.lean#L50) are equivalent on the same relation, reference, origin candidate and displacement. No ambient family classification or choice of field appears in the recovery hypothesis.

## Which conditions can be removed?

| Previous requirement | What is sufficient | What is proved |
|---|---|---|
| A witness that an entry differs from its transpose | The new frame, including unit calibration | [Existence of such an entry](ReturnSingleReduced.lean#L53) |
| A simultaneous motion with a positive diagonal reading | Equal self-comparisons at the incoming and outgoing ends of a step through the origin | [The motion and recurrence](ReturnSingleUnit.lean) |
| A turn that must serve two different contacts | A test of each displacement edge individually | [Shared turns and reflection](ReturnSingleReduced.lean#L35) |
| Restore a non-origin radial target using every comparison in a reading | One positive contact that singles out the target among aligned labels | [The repeated action, row uniqueness and full restoration](ReturnSingleAxis.lean) |
| Returning all the entries of the reference row under simultaneous line motions | One asymmetric cell, and one common positive probe for each paired motion | [Exact return on the whole table](ReturnSingleCell.lean#L77) |

The first four rows describe the new standalone input. The last row gives an equivalent way to test its final clause. The comparison always uses the same reference. The proofs do not classify all input relations up to isomorphism.

### Stationarity and the unit

The stationary case means every paired action fixes the reference row up to equality of all its incidences. The [weak stationary exclusion](ReturnStillWeakRead.lean#L134) rules this out before any cycle, prescribed phase, asymmetric entry or transverse overlap test. The proof uses the hypothetical stationary partition, permutations induced on its three readings and an incompatible count of simultaneous readings. The [weaker geometry](ReturnStillWeakRead.lean#L185) already forces a blank origin and reflection of the forward displacement tests.

Once the underlying base is available, the remaining metric condition has an exact form. Write \(B_e\) for the comparison whose values are read on the \(e\)-axis. For a displacement \(k\to o\to e\), require

\[
 B_e(k,k)=B_e(e,e).
\]

The [metric theorem](ReturnSingleMetric.lean#L38) proves this is equivalent to the previous calibrated frame when the old geometric base is held fixed. The candidate origin and reference already occur in the displacement rule. This comparison is a dimensionless unit test. A physical length scale and the proposed thermal history are separate questions.

### What one cell tests

A probe \(H\) reads a cell \((x,y)\) positively if some \(i\) satisfies \(H(x,i)\) and \(Q(i,y)\). A probe must have a compatible partner. Two cells agree if every such probe gives the same answer at both. The frame [supplies a cell](ReturnSingleCell.lean#L71) that differs from its transpose. Fix any such cell \((x,y)\).

For each admissible pair \(A,B\), take representatives

\[
 A(x,u),\quad A(y,v),\quad B(w,x),\quad B(z,y).
\]

The [test](ReturnSingleCell.lean#L36) only asks for some such representatives and one probe positive at both \((u,v)\) and \((w,z)\). That probe may depend on the pair of motions. Both coordinates go forward under \(A\) and both go backward under \(B\). The test compares the two resulting cells. It places no requirement on either new value agreeing with the original value.

The [algebraic argument](ReturnCentralCell.lean#L37) compares \(a q a^*\) with \(a^* q a\) for the distinguished value \(q\). Its [mixed products](ReturnCentralCross.lean) and [skew part](ReturnCentralProduct.lean) force commutation of the skew elements. The [one-probe proof](ReturnSingleCell.lean#L48) then relates this criterion to the literal standalone datum. It works even when several point labels have identical rows. At fixed marks the [original signed solution](ReturnSingleRecovery.lean#L78) follows in both directions.

## Independent constraints

**The transverse measurement has a specific job.** The [single-edge rule](ReturnSingleStep.lean#L37) allows a destination visible along the reference direction. Otherwise the source must meet the reference. Either that source is radial and has the reference self-reading, or its destination must be visible along the transverse direction and the source must admit an individual turn onto the reference axis.

On three coordinates over the project's constructed complex scalar type, use
\(Q(x,y)\) given by \(\sum_i x_i y_i^*=-1\), reference \(e=(1,0,0)\), transverse direction \(f=(0,1,0)\) and displacement by \(e\). The [formal example](ReturnSingleCounter.lean#L20) passes the other tests, including all paired returns, individual turns, unit agreement at the origin and one positive contact per non-origin radial label. It satisfies the edge rule with the transverse visibility requirement removed. Consider the [two sources](ReturnContactLabGrowth.lean#L85) and their destinations.

| Source | Destination | Reading on the transverse direction |
|---|---|---|
| \((-1,0,0)\) | \((0,0,0)\) | Silent |
| \((-1,0,1)\) | \((0,0,1)\) | Silent |

Their original rows differ. The second source is off the reference axis. The new condition excludes it. More generally, [any two occupied directions in this model](ReturnContactLabActions.lean) have a common invisible occupied direction. No choice of marks rescues the full datum. The example also admits [strictly growing finite induced tables](ReturnSingleCounter.lean#L34) with previous incidences unchanged and new positive contacts. The scalar construction here is internal. We make no identification of this type with the analytic completion of the complex numbers.

**The cyclic condition has a different job.** The [quaternion example](ReturnSingleFailure.lean#L35) satisfies the new frame and has a unique normalized comparison, matching incidence level and strictly growing histories. Every asymmetric cell fails the common-probe test. Growth and individual geometric tests alone therefore do not imply this form of return. Neither example is an exhaustive classification.

## What follows from the input

The [literal statement](ReturnSingleInput.lean#L8) is a property of a binary relation \(Q\) on a type \(X\). It requires symmetry, a displacement preserving agreement along occupied directions, a reference and an origin candidate, a way to recognize each non-origin radial label by one contact, a transverse turn, a test on each displacement edge and return on the reference row for simultaneous motions. These are substantive conditions. Writing the input as a single definition does not make them tautological. The [modular version](ReturnSingleReduced.lean) uses 16 definitions and the Bridge structure. The [standalone version](ReturnSingleLiteral.lean#L37) expresses the same requirement with local abbreviations. Its dependency graph contains the input definition and 13 logical declarations.

The common object is the normalized comparison \(B_e(x,y)\). It is the unique radial label \(t\) such that every admissible probe reads \((x,y)\) and \((e,t)\) alike. In particular the original relation is a level of this comparison. The [arithmetic proof](ReturnSingleRecovery.lean#L35) recovers addition and multiplication from this table and the normalized displacement and identifies them with the operations of the incidence chart. No field or family of spaces occurs in the premise.

The preceding theorem `ent_summary`, applied via [the equivalence of inputs](ReturnSingleLiteral.lean#L54), gives the two link relations as the levels \(-e\) and \(e\) of \(B_e\). Extracting the comparison from either link relation gives back the same \(B_e\) pointwise.

For fixed \(Q,e\) with the required frame and return, [the equation for a solution](ReturnSingleReduced.lean#L66) determines both signed tables up to pointwise agreement. [A solution can be expressed through one face and its partner](ReturnSingleLiteral.lean#L58). The [full result](ReturnSingleTower.lean#L37) recovers the original input on the two link relations, identical readings of quadrance and spread, growth with previous readings retained, and a chart with its arithmetic, point logic, unit, nonzero inverse laws, radial square roots and phase. The theorem also includes the formal temperature response at \(3/2\).

[Existence](ReturnSingleLiteral.lean#L62) separately proves \(\exists X\,Q,\ \mathrm{datum}(Q)\) using a field constructed within the development. Its construction is outside the dependency graphs of arithmetic and full recovery. Neither existence nor the uniqueness of the two tables for fixed marked data proves uniqueness of \(X,Q\), completeness of the scalar field, or selection of the analytic complex plane among all possible models.

### What recording a theorem means

For any fixed \(Q\), proposition \(P\) and two natural depths, the [membership theorem](ReturnSingleTower.lean#L99) gives two exact equivalences.

* Every solution of \(Q\) records \(P\) at those depths if and only if \(\mathrm{datum}(Q)\to P\).
* Some solution of \(Q\) records \(P\) at those depths if and only if \(\mathrm{datum}(Q)\land P\).

The solution records the input and the reading rule itself. A recorded implication retains its hypotheses. A proof of the implication alone does not establish its antecedent. This distinction also applies to results about examples with a specified carrier and to conditional lemmas used in the derivation.

## Reading the evidence

* The 45 new modules contain 193 named theorems and 28 other declarations. See the [local inventory](inventory.md) for their printed types. Three generated helper proofs enter through the example's scalar instance.
* The [proof index](proof-index.tsv) covers all 8,961 theorem declarations in this replay, including the 8,765 from the preceding audit. The [dependency graph](audit.json.gz) lists all 11,588 submitted entries. The kernel generated 106 additional recursors. The [scope table](scopes.md) distinguishes the 5,915 theorem proofs used in full recovery from the entire audited collection. The one-cell argument and arithmetic recovery both avoid Lean's natural numbers and Booleans. The larger theorem uses them for paths, recording depths and signs.
* The [source replay](replay-input.txt) checks the proof dependencies, their owning modules and the reconstruction from an empty environment at trust level zero. It rejects axioms, including `propext`, `Quot.sound` and `Classical.choice`, quotient primitives, partial or unsafe declarations, `sorryAx` and Mathlib dependencies. The [log](replay.log) includes the rejection of a deliberately corrupted recovery proof. The kernel separately checks a generated proof for each original theorem recorded on both faces under `rf_solution` at independently quantified depths.
* The [historical comparison](signature-check.tsv) still leaves 2,435 of 7,343 older names unresolved. Their earlier proofs used all three standard axioms in 2,289 cases, `propext` alone in 130, and `propext` with `Quot.sound` in 16. The check screens names and printed types. A missing exact match can represent a changed formulation, a generated lemma or an outstanding result. These counts do not measure independent mathematical assumptions.
* The audit rests on Lean's type theory, kernel implementation and rules for universes and inductives. It does not derive those rules or prove the consistency of the checker.

## Rechecking

The standalone statement only needs Lean 4.29.1. The evidence and manifest can be checked with Python alone.

```sh
lean ReturnSingleInput.lean
python3 -B check.py
```

**Independent kernel check from the archive.** Use the exact [Lean build](compiler.txt) listed here. The [checker](kernel-check.txt) elaborates the literal datum afresh, checks its type and body against the exported declaration and replays the stored proof terms. The script invokes Lean in an empty temporary directory with the project search paths removed. It compares names, declaration kinds, dependency edges, generated recursors, membership coverage and trust level with the source audit. It uses Lean's native binary format. As with compiled Lean objects, use a trusted copy of the archive. No project object files or Mathlib installation are needed for this check.

```sh
ulimit -s 65520
python3 -B isolated.py
```

To choose the matching compiler explicitly, pass `--lean /absolute/path/to/lean`. The stored proof data carry no module imports or extension entries. The checker itself imports Lean for its implementation. Its empty kernel environment is constructed separately.

**Rebuilding the local sources.** The archive includes the 45 new source modules, the checker and the exported proof terms. To elaborate the source modules again, use the upstream compiled modules indicated in [the search path](lean_path.txt) and [the local compiler script](lean.sh). From the separate working copy, run

```sh
ulimit -s 65520
python3 -B replay.py
```

This rebuilds the local modules in a temporary directory, runs the source audit and compares the full result with the saved evidence. With the working copy's existing objects, `python3 -B replay.py --built` skips compilation. The [export program](kernel-export.txt) is generated by [isolated.py](isolated.py). Its `--export` option recreates the proof data from existing local objects and rechecks them. Regenerate the manifest with `python3 -B archive.py` after any intentional changes.
