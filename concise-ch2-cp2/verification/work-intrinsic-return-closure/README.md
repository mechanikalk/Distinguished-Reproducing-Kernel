# What follows from the return datum

[Read the literal condition](prior/ReturnSingleInput.lean#L8) or start with the [logical strength theorem](ReturnPureBack.lean#L178). All changes are confined to this separate successor of the correspondence package. The standalone statement and all declarations submitted in that predecessor are unchanged.

## Exact dependence on the input

For a type of names X and a binary relation Q on X, write D(Q) for `Concise.ContactInput.datum Q`. This is a quantified geometric condition. It includes a frame, an axis condition, a shift, a turn and a simultaneous return condition for every admissible paired action having the same two components. A leading existential quantifier is part of the obligation to prove D(Q).

1. [Forward](ReturnPureSolution.lean#L54). Given D(Q), the proof recovers a mark and two tables K and L on the original names satisfying the existing predicate `rf_solution Q e K L`. The proof allows repeated names of nonaxial points and either polarity. No chart or equality decision procedure is requested from the caller.
2. [Reverse](ReturnPureBack.lean#L148). Any solution recovers the full original condition. At a given mark e, the marked condition is equivalent to existence of the two solution tables at precisely e. The shift and other witnesses may be reconstructed afresh.
3. [Closure](ReturnPureClosure.lean#L201). The chart extracted from D(Q) and the geometry on its generated points each satisfy D. The generated points form the intersection of all predicates containing the unit and closed under sums, additive inverses, multiplication, multiplicative inverses where defined, square roots and forming points of the coordinate grid. With the induced marks, every point of the restriction is generated again. This establishes idempotence for this construction. Equality with an arbitrary ambient chart remains open.
4. [Root condition](ReturnPureLaw.lean#L94). On a chart satisfying `Start`, the return law at the specified marks is equivalent to every scalar on its reference line having a square root there. The [axis proof](ReturnPureAxis.lean#L128) derives the same equivalence for the axis clause. The forward proof for a literal input gets the roots from the return conditions. A generic source by itself is a weaker hypothesis.

## One pairing and two readings

In scalar notation, let t be the recovered projective pairing of two points on a marked chart. The [first table](ReturnPureAction.lean#L203) reads (1 + t)³. The [partner](ReturnPurePartner.lean#L113) reads the reciprocal of (1 − t)³, with zero sent to zero by the total reciprocal convention. These are relations defined by the products and sums recovered from incidence. Both come from a single [exact action](ReturnPureAction.lean#L129). [Any exact action](ReturnPurePartner.lean#L144) on this chart gives these same readings with the same mark. This is uniqueness of the readings under the stated conditions.

A different twofold choice concerns the [orientation of a comparison](ReturnPurePair.lean#L107). Between generated marked charts there are exactly two coordinate lifts that preserve scalar arithmetic and the adjoint, up to pointwise agreement. They agree on the generated self-adjoint part and take a skew unit to different opposite values. [On the original names](ReturnPureNames.lean#L114), the proof supplies two distinct correspondences with the same domain and range that both carry both tables. Exhaustion applies to the specified coordinate lifts. Other relations on repeated names could exist.

## Exactly what recording proves

The [one-step record](ReturnPureRecords.lean#L236) requires a witness in the first growth stage, verification of the encoded bit at the unit and membership in every fixed range. The [closure](ReturnPureRecords.lean#L243) is the least class of propositions containing the starting statement and closed under both one-step recordings. This avoids choosing a depth, a sign or a numerical encoding. The [same solution](ReturnPureSolution.lean#L82) works for every proposition and every sequence of records. Each endpoint is equivalent to its starting proposition and permits a further step using either table.

For any proposition P, [pure_strength](ReturnPureBack.lean#L178) proves the equivalence

```lean
(∃ e K L, rf_solution Q e K L ∧ pure_record K (pure_record L P)) ↔
  Concise.ContactInput.datum Q ∧ P
```

The two steps are explicit, so this test cannot be passed by choosing a chain of length zero. Reading a record recovers P even for arbitrary tables. Writing the record uses a solution and a proof of P. Applied to D(Q), this recovers the original statement. Applied to an unproved claim, it leaves the same proof obligation. For a conditional theorem the recorded proposition includes its hypotheses. Proving an implication is insufficient to establish its antecedent.

The replay kernel checks a new declaration applying [pure_register](ReturnPureRecords.lean#L290) to each theorem and its exact original type, including the rule itself. The checker inspects the solution and chain arguments and requires the endpoint as the conclusion. This verifies preservation of every checked proof through arbitrary chains. It does not provide a semantic truth predicate, eliminate the rules of Lean's type theory or prove the consistency of that theory.

## Scope of the audit

| Proof set | Submitted declarations | Theorem proofs | Additional recursors | Nat or Bool | Field-model code |
|---|---:|---:|---:|:---:|:---:|
| Reduced | 2,540 | 2,046 | 28 | No | No |
| Larger abstract set | 8,850 | 6,950 | 83 | Yes | No |
| Cumulative | 12,195 | 9,495 | 106 | Yes | Yes |

All three sets were replayed from an empty kernel environment at trust level zero. They rejected a corrupted proof. The checker rejects axioms including `propext`, `Classical.choice` and `Quot.sound`, quotient primitives, unsafe and partial definitions and placeholders. Mathlib and ZFC axiom packages are absent from the checked dependencies. Lean still supplies sorts, dependent functions, propositions, inductives, equality, reduction and proof checking. For example, the literal input has 13 core dependencies. The reduced graph contains 90 declarations owned by Lean's Init modules. The driver that reads and verifies proof data uses Lean tooling outside this graph.

The 14 new source modules contain 122 named theorems and four definitions. Lean generated six further pattern-matching definitions. All new results occur in the reduced replay. The archive verifies the types, owners, kinds and dependency edges of all 12,063 prior declarations against the saved predecessor graph. The larger and cumulative replays also retain earlier formulations using natural-number paths, Boolean signs or numerical recording depths. The cumulative check separately verifies the old paired-depth rule for all 9,495 theorems.

* [Input and proof scopes](scopes.md) lists the literal dependencies and distinguishes the two presentations of the formal datum.
* [Inventory](inventory.md) gives every new declaration type, including its premises, and links to the proofs. The [full theorem index](proof-index.tsv) includes prior statements and the [dependency graph](audit.json.gz) records the edges.
* [Original-input proof](ReturnPureBack.lean#L159), [reduced replay log](pure-kernel.log), [larger replay log](direct-kernel.log), [fresh build](fresh-build.log) and [independent replay](independent.log) give separate checks.

The cumulative graph includes a separate constructed field example proving that some X and Q satisfy D(Q). That example shows nonvacuity. The theorem for a specified Q still requires its geometric condition, or equivalently a solution on that Q. The older `sgl_failure` witness even has a frame and growth while failing the full datum. No proof here deduces the entire condition from bare preservation of prior relationships, rules out all other completions, or uniquely selects analytic CH²/CP². Historical coverage is also separate. The [signature ledger](signature-check.tsv) retains 2,435 open comparisons out of 7,343 historical entries. Those entries are outside the claim of comprehensive correspondence with the earlier corpus.

## Rechecking

Use the exact Lean build in [compiler.txt](compiler.txt) for the native proof data. Work with a trusted copy. The two archives can be checked without the project build.

* [Closure.zip](Closure.zip) contains only the reduced proof data, runner, statement and selected sources. Unpack it in a new directory and run `python3 -B run.py /absolute/path/to/lean` there.
* In the full archive run the following commands. They check saved evidence, replay the cumulative terms independently and re-extract and verify both smaller dependency sets.

```sh
ulimit -s 65520
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B layers.py --lean /absolute/path/to/lean
```

The full [source build](replay.py) is distinct from proof replay. Run `python3 -B replay.py` from the separate development with the earlier project objects at the locations recorded in `lean_path.txt`. It recompiles the local modules in a temporary directory, checks axiom lists, rebuilds the dependency graph and compares all results with the saved audit. The two native replays do not read those locations.
