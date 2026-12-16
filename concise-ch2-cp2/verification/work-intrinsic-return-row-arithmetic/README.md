# Arithmetic and exact return on contact rows

**The direct recovery theorems take one mathematical premise, [`Concise.ContactInput.rows Q`](prior/ReturnRowInput.lean#L8).** From it they recover arithmetic, a Hermitian pairing, projective measurements and two response tables. They allow several names for the same row. The proofs require no separate field, geometric frame, codes for rows or separation of names. An [existence theorem](ReturnArithmeticModels.lean) also constructs an instance without a field premise. Deriving the row condition on a given state from a simpler reproduction principle remains open.

This separate package adds 28 Lean modules containing 298 named theorems, 10 definitions and one structure. The [local inventory](Inventory.md) gives the exact statements and source links. The [proof index](proof-index.tsv) covers the cumulative dependency graph.

## What the datum requires

For a relation `Q : X → X → Prop`, two names agree as rows if they contact exactly the same names. Two names are aligned if they agree as rows or have no common contact. The [input](prior/ReturnRowInput.lean#L8) asks for marks `e, o, f` and relations `M, D, P` satisfying simultaneous conditions.

* Contacts are symmetric. The total, onto shift `M` takes `o` to `e` and carries agreement of readings along each nonempty reference row forward.
* The mark `f` contacts nothing aligned with `e`. A total, onto turn `D` preserves and reflects contacts and takes `f` to `e`. Each shift step satisfies the specified alternative involving contact with the first axis or a contact at the input and an alignment or turn test.
* A pair of motions preserves contacts forward when applied to opposite arguments. Each motion is total and onto and preserves alignment with every reference. The fixed motion `P` has a partner with distinguishable readings at the unit.
* For each name on the first axis outside the row of `o`, a pair `H,J` must realize a two-step path from `e`, a commuting square with `D` at `e`, a conditional two-step return and the specified common endpoint of paths using `H,J,P`.

The 12 declarations reached by the input itself contain neither equality nor arithmetic. The proofs use Lean equality and logic. The [growing example](ReturnArithmeticModels.lean) in `au_failure` retains all earlier contacts and adds a new contact at each step. It fails the row condition even after transport across a bridge preserving and reflecting contacts. This rules out that growth condition alone as a sufficient premise.

## What is recovered

| Result | Scope |
|---|---|
| [`ah_arithmetic`](ReturnArithmeticLaws.lean) | Addition on rows and commutative field laws on the scalar axis, including subtraction, both distributive laws, two-sided inverses of nonzero scalars and a nontrivial involution. Results are unique up to row agreement. The proof gives `1 + 1 ≠ 0`. |
| [`an_from_rows`](ReturnArithmeticNegation.lean#L412) | The unit and its negative are self-adjoint. A quarter turn gives a scalar with square −1 whose adjoint is its negative. Reversal twice recovers the contacts and preserves the class of self-bridges. |
| [`ah_geometry`](ReturnArithmeticGeometry.lean) | Two scalar readings determine each row. The Hermitian pairing `h` has zero diagonal value exactly on the zero row. Contact is tested by contact of the pairing value with the unit. |
| [`aq_projection`, `aq_spread`, `aq_zero`](ReturnArithmeticMeasure.lean) | For nonzero rows, the normalized readings satisfy `t h(x,x) h(y,y) = h(x,y) h(y,x)` and `q + t = 1`. The projective quadrance `q` is the spread of the directions, and `t` is the complementary projection fraction. The readings are self-adjoint and invariant under nonzero rescaling. Zero quadrance detects alignment and unit quadrance detects orthogonality. |

These are relational laws. The [comparison with the earlier chart](ReturnArithmeticBridge.lean) uses `DistinctAxis` separately. The repeated-name example `au_alias` satisfies the new solution predicate while excluding the earlier `rf_solution` at every mark. The direct proof does not settle whether every row presentation has a type of exact row codes.

## Exact return and its limits

[The cubic formulas](ReturnArithmeticCubic.lean#L43) define two ternary tables from one pairing, with responses `(1 + h)³` and `1/(1 − h)³`. The reciprocal is extended by zero at its pole. Both responses are total and single-valued on rows. The unit self-contact test identifies the face whose links recover `Q`. The other face recovers the reversed contact relation.

[The solution criterion](ReturnArithmeticTables.lean) `au_iff` proves

```lean
Concise.ContactInput.rows Q ↔ ∃ e K L, au_solution Q e K L
```

Decoding the appropriate links, checking the marked witnesses there and reevaluating the formulas with the same marks reproduces **both tables at every entry**. The reverse implication uses the row witnesses required by `au_fixed`. The exponent three and the pole convention enter the response definitions. This result leaves open selection of those formulas among alternative responses, uniqueness of the marked solution, a physical length scale, characteristic zero, analytic completeness, identification with ℂ and selection of analytic CH²/CP².

## Recording propositions

[`au_return`](ReturnArithmeticRegister.lean) records the datum, the reconstruction criterion, the fixed tables and the reading rule at arbitrary finite depth on either face. The cumulative checker verifies arbitrary recording chains under `au_solution` and the earlier paired-depth memberships under `rf_solution` for all 10,296 theorems. These checks have distinct solution hypotheses.

The exact strength for a fixed relation is given by [`au_strength`](ReturnArithmeticRegister.lean).

```lean
(∃ e K L, au_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔
  Concise.ContactInput.rows Q ∧ Z
```

Even allowing the carrier and relation to vary, [`au_recorded`](ReturnArithmeticModels.lean) proves that such a record exists exactly when `Z` holds. Recording an implication preserves its premises. The registration procedure takes a proof and cannot discharge an unproved axiom or supply Lean's inference rules.

## Kernel and premise audits

| Replay scope | Submitted declarations | Theorems | Additional generated recursors |
|---|---:|---:|---:|
| [Scalar arithmetic](Field.zip) | 483 | 369 | 9 |
| [Direct recovery and registration](Arithmetic.zip) | 634 | 494 | 9 |
| [Cumulative proof graph](audit.json.gz) | 13,140 | 10,296 | 107 |

These scopes overlap. The two smaller replays omit Nat, Bool, concrete models and the comparison with the earlier chart. The cumulative graph includes the prior 12,805 declarations, the new declarations and their additional dependencies. Model construction uses concrete arithmetic separately from the abstract recovery.

The [field log](field-kernel.log), [direct log](pure-kernel.log) and [cumulative log](independent.log) give the replay results. The [independent checker](isolated.py) replays submitted terms in an empty Lean kernel environment at trust level zero, checks the dependency graph and matches four standalone input definitions against the saved terms. Each replay rejected a corrupted proof. A [statement mutation](mutation.log) deleting the period clause remained well typed and failed the comparison with the stored input. This tests fidelity of the statement. It does not establish logical independence of the clause.

The audited graph contains no axiom declarations, quotient primitives, Mathlib, `sorryAx`, `propext`, `Quot.sound` or `Classical.choice`. The [offline checker](check.py) excludes the [historical selection modules](forbidden.txt). Lean's type theory and kernel remain the basis of verification.

The [premise audit](premises.tsv) [completed](premises.log) for every theorem. It classifies outer arguments using the kernel type checker after replay. Of 10,296 theorem types, **9,043** have an outer proposition-valued argument and **123** have no outer binders. The [raw results](binders.json.gz) measure syntax. A data argument can carry laws, and using an equivalence in one direction still requires its antecedent.

## Historical scope

The [historical ledger](historical.tsv) retains all 7,343 prior classifications. **2,435 comparisons remain open.** The [signature comparison](signature-check.tsv) checks printed forms. The [separate type audit](history/type-audit.tsv) of the historical library, which includes Mathlib, found 2,280 statements whose types depend on axioms, 153 generated proposition equalities with axiom-free types and two completeness statements involving witness extraction. The [per-axiom flags](history/axioms-by-type.tsv) overlap. A [checked example](prior/HistoricalEqualityBoundary.lean#L11) would entail dependent function extensionality. None of these open comparisons is counted as a recovered proof.

## Reproduction

From a trusted unpacked archive, use Python 3 and the Lean build in [compiler.txt](compiler.txt). Independent replay requires no checkout of the upstream project.

```sh
python3 -B isolated.py --lean /absolute/path/to/lean
```

The following commands check the archived evidence offline, repeat the premise audit, run both smaller archives in fresh directories and test the altered input, respectively.

```sh
python3 -B check.py
python3 -B premises.py --lean /absolute/path/to/lean
python3 -B test_archives.py /absolute/path/to/lean
python3 -B mutation.py /absolute/path/to/lean
```

On the original build machine, `python3 -B replay.py` rebuilds the 28 local modules in a temporary directory using upstream modules located through [lean_path.txt](lean_path.txt). The [fresh build](fresh-build.log) reproduced exactly the recorded proof graph, axiom checks and registration results. The separate historical refresh via `bash history/refresh.sh` requires the historical build. Neither operation is required for independent kernel replay.
