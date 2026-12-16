# Recovering global return from local repetitions

Read [the new standalone sentence](ReturnBareInput.lean#L8), [the prior sentence](prior/ReturnSingleInput.lean#L8), [the equivalence](ReturnBareLiteral.lean#L57) and [the common recovery theorem](ReturnBareRecovery.lean#L69). This separate copy preserves the earlier statement. It proves that both conditions on the same contact relation Q have the same solutions.

## What changed in the input

Previously the sentence required every simultaneous motion to return all readings on the reference row. Equality of readings itself tested all paired motions. The new sentence drops both universal tests. Every explicit quantifier over a motion is existential. Universal tests still run over the names in X. All witnesses are relations, so a square below means two paths that have a common endpoint.

The sentence retains substantive geometry. It calls for symmetric contacts Q, a shift M taking o to e, a transverse turn D taking f to e, silence of f on the reference axis, a test on each displacement, and uniqueness of the names of reference-axis rows. The axis of e consists of e and the names sharing no contact with e. The clause for displacement is weaker than the earlier one. The [forward-map variant](ReturnBareTurnForward.lean#L73) also explains how to recover the turn tests using auxiliary maps that preserve contacts in one direction.

A pair H, J consists of total, onto motions preserving every direction membership, with the joint requirement that H on the left and J on the right preserve positive contacts. For each reference-axis point a other than o, choose a pair and a point i with **e → i → a** under H. The same choice has to work for these three tests.

| Test | Required observation | What the proof recovers |
|---|---|---|
| Transverse | H after D and D after H meet starting at e. | D preserves every paired reading on the whole carrier. |
| Incoming point | If M takes a to o, two more H steps reach e. | The unit calibration and a four-step return on every comparison row. |
| Repetition | For each axis point b other than o, some paired motion P takes e to b and i to an endpoint of H from b. | All first components commute on rows. Every admissible pair reproduces all readings. |

In the last test P may depend on both a and b. No common choice function is needed. Locality here refers to the paths being tested. Being a paired motion still depends on the entire relation.

The [fixed-witness equivalence](ReturnBareMarked.lean#L58) preserves e, o, f, M and D. The [pointed equivalence](ReturnBareMarked.lean#L84) retains e when passing to solution tables. In particular the proof does not change the unit to fix a failed test.

## Why a local test suffices

On the resulting geometry two first components with the same image of e on comparison rows agree everywhere on rows. [Faithfulness](ReturnBareOrder.lean#L37) first replaces the existential witness P by any admissible motion with that image. Applying the same argument to the two composite paths propagates their agreement from e to every input. This passes to the square of H. Because those squares reach every required point, it passes again to every first component. The [return theorem](ReturnBareCycle.lean#L52) moves both input names through an arbitrary admissible pair and proves equivalence of all readings, including negative answers.

The proof of [global propagation](ReturnBareMarked.lean#L48) uses the turn and the repetitions. The separate [paired-action argument](ReturnBareCycle.lean#L52) needs the geometric base and the repetition test alone. Conversely [calibration](ReturnBarePeriod.lean#L62) uses a single returning path. [Combining the tests](ReturnBarePartial.lean#L84) proves that the witnesses for initially separate conditions can be required to agree.

The [independence theorem](ReturnBareModels.lean#L49) uses the earlier growing quaternion example. It meets every condition in the new sentence with the final repetition clause deleted. It has strict growth, retention of earlier contacts and a new contact at each stage. It fails the full sentence for every possible choice of marks. Thus growth in the precise sense tested there does not force this last clause. A [separate constructed example](ReturnBareModels.lean#L39) satisfies the whole sentence and records it in the two tables.

## Arithmetic on the original names

The [operation definitions](ReturnBareProduct.lean#L37) use the same motions as the input. If H sends the unit to a nonzero a, follow H from x to multiply x by a. Going backwards from e through H gives the inverse of a. Going backwards through its partner J gives the adjoint. The proof establishes [both inverse laws and uniqueness](ReturnBareInverse.lean#L70) with that one pair. Zero multiplication is defined separately.

For [addition](ReturnBareSum.lean#L39), follow the two ends of a single unit increment through H. The [increment](ReturnBareIncrement.lean#L38) uses the observed shift. When e contacts itself, first apply the opposite recovered from all incidence symmetries. The proof shows the same intrinsic sum for either polarity. [Subtraction](ReturnBareDifference.lean#L80) applies the opposite to the second input and adds. The result is the unique axis point z satisfying z + b = a. Both operations [agree on one chart](ReturnBareSum.lean#L77) with the corresponding projective constructions.

For the target opposite to e, the intermediate point i is forced to be a [skew-adjoint unit](ReturnBareSkew.lean#L39). The corresponding motion is a [simultaneous contact symmetry](ReturnBareRotation.lean#L38). Its second application gives intrinsic negation on every row. The proof supplies the cycle

```
e → i → −e → −i → e
```

with i* = −i = i⁻¹ and e* = e. This conclusion concerns the same action on both faces. The arguments do not assign self-adjointness to one space and skew-adjointness exclusively to the other. The [two-polarity result](ReturnBareLiteral.lean#L78) retains the same solution tables, with exactly two compatible contact relations for any fixed solution and mark.

## Foundational scope

For a specified relation Q the single geometric premise is now `Concise.ContactInput.squares Q`. [A solution implies it and conversely](ReturnBareLiteral.lean#L61). For any proposition P, the [logical strength theorem](ReturnBareLiteral.lean#L65) specializes to

```lean
(∃ e K L, rf_solution Q e K L ∧ pure_record K (pure_record L P)) ↔
  Concise.ContactInput.squares Q ∧ P
```

The [case of the sentence itself](ReturnBareLiteral.lean#L70) closes. A record of an arbitrary P still requires P. These proofs use Lean's logic and kernel. They leave the unique selection of a completed analytic field and of analytic CH²/CP² open. The new statement gives an equivalent set of local tests. It does not derive the remaining geometry from an unqualified requirement that the state reproduce itself.

## What the kernel checked

| Independently replayed selection | Declarations | Theorems | Extra recursors |
|---|---:|---:|---:|
| [Local propagation before calibration](row-kernel.log) | 379 | 263 | 4 |
| [Reduced recovery](pure-kernel.log) | 3,005 | 2,436 | 28 |
| [Larger selection without models](direct-kernel.log) | 9,253 | 7,286 | 83 |
| [Cumulative development](independent.log) | 12,596 | 9,829 | 106 |

The selections overlap. The first replay isolates the implications from the geometric base and the local repetition test. It contains neither standalone condition, the unit calibration law, arithmetic operations nor the solution predicate. The second includes the preceding reduced package and all 118 new declarations outside the two model theorems. These two smaller graphs exclude Nat and Bool. The larger selections retain earlier uses of those types. The cumulative replay also includes the constructive existence and independence examples.

All replays start from an empty Lean kernel environment at trust level zero. They reject a corrupted proof. The submitted proof graphs exclude axiom declarations, quotient primitives, Mathlib, `sorryAx`, `Classical.choice` and `propext`. Checking software uses ordinary Lean and Python outside those graphs. Both standalone definitions were independently elaborated and compared with the stored proof data. The [mutation test](mutation.log) removed the four-step clause in a temporary copy. Both sentences elaborated. The checker rejected the changed body. This is a test of statement matching. It says nothing on its own about logical independence.

The [fresh build](fresh-build.log) recompiles all 25 new source modules. The [axiom log](replay.log) checks each of their 100 named theorems and 20 definitions. Compared with the preceding cumulative graph, there are 101 additional proofs. The [one extra](extra.tsv) is the earlier `dc_rows` about the same-row relation. There are also 12 generated helper definitions. The recording checks preserve all theorem hypotheses.

* [Dependencies and scopes](scopes.md) separates all selections and shows which declarations enter the statements.
* [Local inventory](inventory.md) links to each new declaration. [The full index](proof-index.tsv) and [proof graph](audit.json.gz) include earlier results.
* [The earlier correspondence ledger](signature-check.tsv) still has 2,435 unresolved comparisons out of 7,343 historical entries, including generated names. Verification of this package does not establish complete historical coverage.

## Rechecking

Use a trusted copy with the exact Lean build in [compiler.txt](compiler.txt). Native proof data are specific to the compiler build. Unpack [Rows.zip](Rows.zip) for the propagation theorem or [Squares.zip](Squares.zip) for the reduced development. Run `python3 -B run.py /absolute/path/to/lean` inside either extracted directory. The source excerpts aid reading. The independent replays need no project objects.

In the full archive, run these commands from the extracted directory.

```sh
ulimit -s 65520
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B layers.py --lean /absolute/path/to/lean
python3 -B rows.py --lean /absolute/path/to/lean
python3 -B mutation.py /absolute/path/to/lean
```

The [fresh source build](replay.py) is a separate check. It requires the earlier project objects at the locations recorded in `lean_path.txt`. In the development directory run `python3 -B replay.py`. This uses a temporary directory, compares the newly compiled declarations, axiom reports and dependency graph against the saved results, and leaves the earlier packages untouched.
