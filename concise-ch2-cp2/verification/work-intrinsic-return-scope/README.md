# What follows from the formal datum?

[Motion proof](ReturnScopeMotion.lean#L104) · [Recording proofs](ReturnScopeRecord.lean#L38) · [Eight new statements](scope-inventory.md) · [Input expansion and dependency counts](scope-scopes.md) · [Kernel log](scope-replay.log)

The [recovery theorem](prior/meet-input.txt#L4662) takes one mathematical hypothesis, `mt_datum Q`, for an arbitrary type of labels and binary incidence relation. A [closed witness](ReturnScopeRecord.lean#L76) supplies a relation satisfying it and a solution that records its own datum at every finite depth. Existence here uses a constructed example. The universal recovery proof is independent of the example.

## What the one premise contains

The [datum and process](prior/meet-input.txt#L4558) require a symmetric relation and witnesses for two marks, a simultaneous line motion and a displacement. On the incidence obtained by moving columns, the process requires symmetry, displacement with a contact test, no stationary point on the reference direction, alignment by incidence symmetries, a transverse motion passing the return trials and trials for all simultaneous line motions. A trial includes a walk with an isolated comparison and a common positive comparison for two product orders. These requirements operate jointly.

The expansion contains 18 project definitions, two structures and their constructors, and 13 logical declarations. None is a theorem. There is no scalar field, kernel formula, family list, temperature, natural number type or Boolean type in this expansion. Walks still express iteration by quantification over predicates. The number of definitions does not count independent assumptions.

| Stage | Checked conclusion |
|---|---|
| On the given labels | Unique origin, a distinct reference, two total relational tables, agreement of the quadrance and spread readings, and return of the datum on each face. |
| For fixed incidence and reference | The [solution equation](prior/meet-input.txt#L4590) characterizes both tables entry by entry by the two cubic formulas. The 52 declarations needed to state the separate reproduction rule contain neither the cubic formula nor the input predicate. This identifies the cubic relative to that rule. |
| On the chart where equal rows identify a single point | Transport of geometric operations, nonzero scalars with unique two-sided inverses, radial square roots, point logic, a unique uniform unit relative to the compact table, an axial phase and the formal response at index 3/2. |
| Outside these conclusions | Derivation of all motion and trial requirements from informal reproduction, analytic completion, uniqueness of the full CH²/CP² geometry and an absolute physical length. |

[Closed examples](prior/meet-input.txt#L4834) exhibit one admissible incidence failing a joint completion test and two admissible solutions which disagree on whether the second face attains twice the unit on an interior pair.

## Two distinct actions

The [joint theorem](ReturnScopeMotion.lean#L104) uses the same witnesses throughout.

* Every total and onto incidence symmetry fixes the unique empty row \(o\). The simultaneous motion \(D\) is such a symmetry.
* The displacement \(M\) takes \(o\) to the distinct reference \(e\). It changes incidence in both directions. In fact [the proof](ReturnScopeMotion.lean#L38) gives a lost and a gained positive comparison for **every** total and onto column motion paired with \(M\). A row entering \(o\) loses a contact. The row moving from \(o\) to \(e\) gains one.
* [History growth](ReturnScopeMotion.lean#L89) is by inclusion. Starting anywhere, each step adds exactly one class of rows to the observations. Every triple of previously observed labels keeps its reading on both fixed tables. The inclusion accounts for retention. Strict gain of a row is the additional dynamical result.

Consequently identifying the displacement with a symmetry preserving all entries of \(Q\) would contradict the present datum. This conclusion concerns incidence on the original labels. It leaves room for symmetries of other structures.

## What membership proves

Write \(R(P)\) for recording \(P\) on the two faces at any fixed finite depths. The solutions below range over the reference and both tables for a given \(Q\).

| Checked proposition | Equivalent to |
|---|---|
| [Some solution records \(P\)](ReturnScopeRecord.lean#L38) | \(\mathrm{mt\_datum}(Q)\land P\) |
| [Every solution records \(P\)](ReturnScopeRecord.lean#L52) | \(\mathrm{mt\_datum}(Q)\to P\) |
| [On a fixed solution, for all \(P\), a record of \(H\to P\) suffices to infer \(P\)](ReturnScopeRecord.lean#L66) | \(H\) |

For the last equivalence, test the proposed rule with \(P=H\). The table can record \(H\to H\). Applying the rule then supplies \(H\). Conversely a proof of \(H\) allows ordinary application of any recorded implication. Recovering an assumption via an independent argument remains possible. Recording a conditional alone cannot discharge its premise.

## Audit

The two new Lean modules add eight theorems and no definitions. Each theorem has an empty axiom list. The [argument separating the motions](ReturnScopeMotion.lean#L61) needs 214 declarations including 141 theorem proofs. It has no dependency on the recovery tower or concrete examples.

The recovery theorem `mt_tower` alone reaches **7,040 declarations including 5,464 proofs**. The combined check, including concrete examples, covers **10,380 submitted declarations including 7,955 proofs**, plus 105 generated recursors. The Lean 4.29.1 kernel began at trust level zero with no imports. A corrupted proof was rejected. All 7,955 proofs passed the finite-depth recording checks under `WholeComparison`, with hypotheses retained.

The source elaborator uses compiled predecessor modules. Their import paths include old four-family search code, which contributes no declarations to the checked graph. Mathlib is absent from both the source imports and the proof graph. The graph excludes external axioms, proof holes and quotient primitives. Lean type formation, inference, equality and inductive types remain foundational. The larger proofs use natural numbers and Booleans.

## Older statements

A separate [ledger](prior/coherence-history.json) classifies names in 42 historical reports. The hashes and exact set of names were checked against the live reports. There are 4,908 retained out of 7,343 names, including generated equations, results with hypotheses and isolated legacy proofs. Some legacy proofs use Mathlib and Drk. Only 155 historical theorem names occur in the dependency graph of `mt_tower`. This comparison by name cannot identify mathematically equivalent reformulations.

The original report accounts for 1,337 retained and all 2,435 outstanding names. The outstanding groups comprise 2,271 historical types under review, 162 literal proposition equalities and two proof-search statements. This count measures coverage at historical signatures. It gives no count of missing geometric assumptions. No new historical credit is assigned here.

## Verification

Run `python3 -B check_scope.py` to validate the saved input, theorem signatures, scope graphs, ledger, reports and manifest offline. In the original workspace `python3 -B check_scope.py --history` also checks the 42 predecessor reports. For a fresh replay with the local pinned Lean installation and predecessor modules, use

```sh
ulimit -s 65520
python3 -B replay_scope.py
```

The archive includes the predecessor's combined Lean input and the ledger. The two local modules were also compiled separately. The fresh combined replay runs in a temporary directory without their compiled objects.
