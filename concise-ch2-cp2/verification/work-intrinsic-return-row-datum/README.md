# Where the formal datum enters the proof

**The full formal datum suffices for the main recovery theorem.** For a supplied relation Q, the only propositional premise of `op_recovery` is [phase Q](prior/ReturnOneInput.lean#L8). It gives both solution tables, arithmetic on the specified axis, two-sided inverses and the quarter turn. The earlier measurement theorems `mg_from_input` and `UnitExterior.exterior_from_return` each take [datum Q](prior/ReturnSingleInput.lean#L8), which is equivalent to phase Q by `op_prior`. These are mathematical conditions on Q. Deriving them solely from preserving previous relationships while adding new ones remains open.

All new code is in a separate package. The earlier predicates, theorem statements and archives are unchanged. This extension contains 14 modules with 88 theorems and 9 definitions. The separate proof packages are [Motion.zip](Motion.zip) and [RowDatum.zip](RowDatum.zip).

## What the relationships themselves force

A row is everything a name contacts. Two names agree as rows when they contact exactly the same names. The [row condition](ReturnRowInput.lean#L8) replaces tests of identity by agreement of readings. Its entire definition uses a binary relation with logical connectives and quantifiers. The 12 declarations in its dependency graph include neither equality nor arithmetic. Its proofs still use Lean equality.

The condition requires symmetry, a shift, a turn, a split according to the contacts observed, one distinguishing paired motion, and specified repetition and return paths on the reference axis. It encodes considerably more than the existence of a growing state.

| Input | Checked conclusion |
|---|---|
| [Row condition](ReturnRowInput.lean#L8) | [Two-way preservation and cyclic reading](ReturnRowRecovery.lean#L41) hold for all admissible pairs. A single chosen phase works throughout. |
| [Two presentations linked by a bridge](ReturnRowLiteral.lean#L109) | The row condition holds on one precisely when it holds on the other. A bridge covers both sets of names and preserves and reflects contacts. Names may repeat. |
| Row condition and an independently witnessed geometric frame | [Arithmetic and both tables](ReturnRowRecovery.lean#L49) are recovered at that frame. The witnesses of the two conditions can be at different points. [The joint condition](ReturnRowJoint.lean#L69) is equivalent to the original phase Q. |
| Row condition and codes for rows | [Both faces and arbitrary recording](ReturnRowRecovery.lean#L83) are recovered on the given set of names, allowing repeated names. This criterion is necessary and sufficient. |
| [An explicit instance](ReturnRowModels.lean#L39) | A relation satisfying both the old and new requirements exists without a field premise. Construction of the example uses concrete arithmetic outside the abstract recovery proof. |

### What changed in the solution

The [factorization](ReturnRowSolution.lean#L45) is definitional. For fixed e, K and L the old `rf_solution` is exactly `DistinctAxis Q e ∧ rw_solution Q e K L`. The new predicate retains the same response law, exactness, two polarities, mark and table transport. A [counterexample](ReturnRowModels.lean#L58) satisfies the row condition, admits codes and both tables, and passes the endpoint checks. No mark on that presentation satisfies the old solution. In the other direction, [a growing example](ReturnRowModels.lean#L75) has the frame and codes but fails the row condition in every equivalent presentation. Each step retains the old contacts and adds a new contact.

The remaining question for the weaker input is precise.

```lean
∀ {X : Type} (Q : X → X → Prop), Concise.ContactInput.rows Q → rw_indexed Q
```

[Codes](ReturnRowIndex.lean#L38) are labels in a type. Every name must have a label, and two assigned labels must be equal exactly when the rows agree. No representative is selected. A [geometric frame supplies codes](ReturnRowIndex.lean#L115) before the cyclic test. With a marked row witness it suffices to [enforce unique labels only along its axis](ReturnRowAxis.lean#L86), provided sharing a label anywhere implies row agreement. The example with repeated names separates the two solution predicates. It leaves the displayed implication open.

### What is unique

The shared object in this result is the marked ordered pair of comparison tables. [Reading the links](ReturnRowDual.lean#L56) gives the two contact relations. [The classification](ReturnRowDual.lean#L91) fixes the mark and the tables. Exactly two relations are compatible up to agreement on every entry. They are distinct, [reversal twice recovers the first](ReturnRowDual.lean#L103), and [their symmetries agree](ReturnRowDual.lean#L124). The statement does not establish that the bare reproduction rule uniquely selects the tables, an analytic completion, the scalar field ℂ or analytic CH²/CP².

## Axioms, premises and membership

The [full replay](independent.log) used an empty Lean kernel environment with trust level zero. It checked 12,805 submitted declarations including 9,983 theorems, with 106 extra kernel-generated recursors. It matched the saved dependency graph, rejected an invalid proof and checked two ways of recording every theorem. The submitted graph contains no axiom declarations, quotient primitives, Mathlib, `sorryAx`, `propext`, `Quot.sound` or `Classical.choice`. The source checker also excludes the [old selection modules](forbidden.txt). Lean's type theory and kernel rules are used throughout.

| Independent replay | Declarations | Theorems | Extra recursors |
|---|---:|---:|---:|
| [Row condition to cyclic reading](motion-kernel.log) | 150 | 83 | 3 |
| [All local abstract results with their dependencies](pure-kernel.log) | 2,540 | 2,006 | 27 |
| [Cumulative graph including constructed models](independent.log) | 12,805 | 9,983 | 106 |

The scopes overlap. The small graph excludes row codes, axis separation, solution predicates and arithmetic operations. Both smaller graphs exclude Nat, Bool and the concrete field models. Removing a period clause leaves a well-typed input which [the checker rejects against the original proof data](mutation.log). This tests statement fidelity. It does not prove independence of the clause.

The [premise audit](premises.tsv) inspected all 9,983 theorem types after replay. **8,744** have at least one proposition-valued argument among their outer binders. Many of these are ordinary intermediate implications. Only **120** have no outer binders at all. Other theorems may quantify over types, relations, structures or data carrying additional laws. These counts measure syntax. An equivalence can have no outer proof argument and still require proving its left side to obtain its right side. The [proof inventory](proof-index.tsv) lists every declaration and printed type. The [local guide](Inventory.md) includes source links and closure counts.

Every checked theorem can be recorded along arbitrary finite chains of either table under `rw_solution`. Both original tables also passed the independent depth checks under `rf_solution`. A recorded implication retains its hypotheses. The [reading law](ReturnRowRegister.lean#L54) recovers the proposition itself at every depth. Even if the carrier and tables may vary, [recorded P is equivalent to P](ReturnRowModels.lean#L48). Recording an axiom would therefore require a proof of that axiom. These checks do not derive the inference rules of Lean.

## Historical coverage

[All 7,343 historical statements](historical.tsv) retain their prior classifications. The [2,435 unresolved comparisons](signature-check.tsv) were separately inspected against the historical library, which includes Mathlib. The [type audit](history/type-audit.tsv) found 2,280 with an axiom in the dependencies of the statement itself, 153 generated proposition equalities with axiom-free types and two completeness statements involving witness extraction. [Per-axiom flags](history/axioms-by-type.tsv) overlap. The [checked example](prior/HistoricalEqualityBoundary.lean#L11) shows how one historical equality would entail dependent function extensionality. No historical comparison was promoted to a proof in this package.

## Reproduction

Use a trusted archive and the exact build in [compiler.txt](compiler.txt). The independent checks use stock Lean and Python 3 without the original project modules.

```sh
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B premises.py --lean /absolute/path/to/lean
python3 -B test_archives.py /absolute/path/to/lean
python3 -B mutation.py /absolute/path/to/lean
```

The first command checks the evidence and inventory offline. The second replays all proof terms. The third repeats kernel replay and uses the kernel type checker to classify each outer argument. The fourth runs both smaller archives from clean directories. The fifth checks a deliberately altered statement.

On the original machine, `python3 -B replay.py` rebuilds all 14 local modules in a temporary directory using the previously built upstream modules named by `lean_path.txt`. It compares declarations, dependencies, output and axiom reports against the stored evidence. The [fresh rebuild](fresh-build.log) passed. The separate historical command `bash history/refresh.sh` requires the original historical build. The independent proof replay does not require it.
