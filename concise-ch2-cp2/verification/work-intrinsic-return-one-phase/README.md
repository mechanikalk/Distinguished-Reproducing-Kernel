# One fixed motion and the scope of recovery

Start with the [standalone condition on Q](ReturnOneInput.lean#L8), the [main recovery result](ReturnOneRecovery.lean#L38) and the [five results isolated for replay](recovery-roots.tsv). The input and all new Lean files are in this separate package. They leave both earlier formulations unchanged.

## What follows from which input

| Question | What the Lean proof establishes |
|---|---|
| Which relations qualify? | For any carrier X and binary relation Q, [phase Q](ReturnOneLiteral.lean#L80), [squares Q](prior/ReturnBareInput.lean#L8), the earlier [datum Q](prior/ReturnSingleInput.lean#L8) and [existence of solution tables for Q](ReturnOneLiteral.lean#L89) are equivalent. |
| Does an example exist? | [Yes](ReturnOneModels.lean#L38). The concrete construction supplies a carrier, a contact relation and two tables that record the condition. This result has no field or geometric premise. It uses arithmetic on constructed objects outside the abstract proof. |
| Does formal recovery need a field, a choice of family, or a separate list of geometric hypotheses? | [Recovery](ReturnOneRecovery.lean#L38) for a given relation takes only `Concise.ContactInput.phase Q` as a proposition. It recovers the observations, all paired readings, arithmetic on the named axis, both inverse laws, a skew quarter-turn and two compatible polarities of the same tables. |
| How are the measurements obtained? | [op_prior](ReturnOneLiteral.lean#L86) supplies the original datum. Then `mg_from_input` gives the two signed forms, normalized readings and their domains. `UnitExterior.exterior_from_return` gives the exterior construction for polar lines. The [focused replay](Recovery.zip) contains their exact types and proofs. |
| What is unique? | With the mark and ordered pair of solution tables fixed, there are exactly two compatible contact relations up to agreement on all pairs of names. In a recovered chart the responses use the same pairing h, giving (1 + h)³ and the total reciprocal of (1 − h)³. The uniqueness statements concern the specified return rule. They leave open uniqueness of an analytic completion, of the complex field, and of analytic CH²/CP² from bare reproduction. |

The input is a mathematical condition. It uses Lean's type theory, propositions, relations, equality and logical operations. A graph free of axiom declarations still uses these rules. The original problem of deriving every geometric condition just from preserving old relationships and producing new ones remains open. The tests below locate two difficulties.

## How the input has changed

The [first formulation](prior/ReturnSingleInput.lean#L8) tests all simultaneous motions. The [next one](prior/ReturnBareInput.lean#L8) checks a local comparison for each pair of nonzero axis destinations a and b. The [new one](ReturnOneInput.lean#L8) uses one distinguishing motion P for the entire axis. Its last universal test has **one** destination a. All quantifiers over motion witnesses in that statement are existential. Being a motion still requires conditions on the whole table.

* **Observed shift.** The relation B records which contacts the destination of x has. Every B row is a Q row and conversely. A one-way test transfers positive contacts when source rows agree on a direction. The [recovered shift](ReturnPointObserve.lean#L40) relates x to u when B(x,–) agrees everywhere with Q(u,–). The theorem [reads B back](ReturnPointConditions.lean) at every x and t. Existence of the observed table and the transverse turn D remains part of the condition.
* **Column test.** Two names aligned with the reference axis sharing a contact must be equal. This [suffices for separation](ReturnOneGrid.lean#L54). [Uniqueness of evaluation at e](ReturnPointEvaluation.lean) for every admissible first component is another equivalent formulation in the square setting.
* **Calibration.** The point that shifts to the origin is identified [before calibration](ReturnPointIncoming.lean#L40) by being on the reference axis and contacting the unit. This is why the four-step test uses only Q(a,e).
* **One motion.** Strip the final repetition clause from the previous squares statement. Its remaining conditions [already supply a distinguishing motion](ReturnOnePhase.lean#L89). Choose any such P. This means there is a paired partner T for which the forward image of e under P differs from a preimage of e under T. There is no requirement that the chosen P be the eventual quarter-turn.

For each nonzero destination a, H takes e to i and i to a. The same H has to pass the transverse test with D and the calibration test whenever it applies. Write A for H followed by H, and C for the reverse of J followed by the reverse of J, where J is H's partner. The final requirement is that these two paths starting at e meet at one name.

```
e  → C → b → P → c → A → z
e  → A → a → C → d → P → z
```

The [partner lemma](ReturnOnePaths.lean#L38) shows why checking one chosen pair at each destination suffices. Two first components taking e to a have the same action on rows. By the pairing law their reversed partners also agree on rows. The [replacement proof](ReturnOnePaths.lean#L56) transports the two paths to any other pair taking e to a. On the recovered chart this is the cyclic identity x(p x*) = (p x*)x for a fixed p differing from its adjoint. The earlier proof applies the identity at x and 1+x to show that p commutes with all scalars, then cancels p to deduce normality. The [resulting equivalence](ReturnOnePhase.lean#L79) recovers global return. The [fixed-witness theorem](ReturnOneGrid.lean#L94) preserves e, o, f, the shift M and the turn D.

## What remains essential

* The [growing example](ReturnOneModels.lean#L69) has a new contact at each stage and preserves every older contact. It satisfies the earlier square conditions with the repetition clause erased. It has distinguishing motions, yet **every** such motion fails the new test. No change of mark supplies a solution. This conclusion concerns that precise growth law.
* The [duplicate-name example](ReturnPointFailure.lean#L37) starts from any squares instance and duplicates names known to differ from both e and o. It preserves every other square test, keeps e and o individually unique and admits no solution at any mark. This tests weakening separation in the earlier squares statement. It leaves open other ways of specifying the point names.

## Registering the recovery rules

The [fold theorem](ReturnOneRecovery.lean#L75) records the datum, the equivalences, the arbitrary-phase criterion and the rule for reading back registrations. It allows arbitrary finite interleavings of the two faces. The [logical strength theorem](ReturnOneModels.lean#L48) also removes the fixed input from the comparison. For any proposition Z it proves

```lean
(∃ (X : Type) (Q : X → X → Prop), ∃ e K L,
    rf_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔ Z
```

The forward implication reads Z back. The reverse implication uses a concrete solution and a proof of Z. Consequently a registration of any of Lean's three familiar axioms by this method would itself give a proof of that axiom. The replay needs none of them.

## Historical statements

The [correspondence ledger](signature-check.tsv) tracks **2,435 unresolved comparisons out of 7,343 historical entries**. The [new audit](history/type-audit.tsv) starts from the constants in each of those 2,435 theorem types and follows the declarations they use. This is a separate inspection of the compiled historical library, which contains Mathlib. It has no role in the recovery proofs. A dependence in a historical type can disappear when the mathematics is restated using reconstructed objects.

| Dependency of the historical type | Count |
|---|---:|
| All three of propext, Quot.sound and Classical.choice | 2,269 |
| Only propext and Quot.sound | 2 |
| Only propext | 9 |
| No axiom, generated proposition equality using Mathlib | 75 |
| No axiom or Mathlib, generated proposition equality using Nat or Bool | 61 |
| No axiom, Mathlib, Nat or Bool, generated proposition equality | 17 |
| Two completeness statements involving Mathlib's Function.update | 2 |

The [individual flags](history/axioms-by-type.tsv) document the overlap. All 153 generated equalities with axiom-free types failed the direct definitional equality check. This leaves other proof methods open. For one of the 17 strict cases, [CrossAux](HistoricalEqualityBoundary.lean#L11), Lean [checked the exact historical type up to renaming universes](history/check.log). [op_historical](ReturnOneModels.lean#L62) proves that registering it in any solution would yield dependent function extensionality. A proof of this implication does not supply that equality. The remaining two completeness statements still require witness extraction.

The audit records which historical formulations are difficult to reuse. It does not turn a name match into a theorem, prove independence, or count all generated lemmas as separate mathematical conjectures. No historical comparison was promoted to a proved match here.

## What was checked

| Replayed set | Submitted declarations | Theorems | Additional recursors |
|---|---:|---:|---:|
| [Earlier propagation without calibration](row-kernel.log) | 379 | 263 | 4 |
| [Five recovery results and their dependencies](recovery-kernel.log) | 2,628 | 2,082 | 27 |
| [Reduced development](pure-kernel.log) | 3,107 | 2,498 | 29 |
| [Larger development without field models](direct-kernel.log) | 9,353 | 7,348 | 83 |
| [Cumulative development with examples](independent.log) | 12,695 | 9,895 | 106 |

Each row was replayed separately in an initially empty Lean kernel environment at trust level zero. Counts overlap. In particular, the 1,902 theorems used by `op_recovery` belong to the second row. The three smaller graphs exclude Nat and Bool. The cumulative graph excludes axiom declarations, quotient primitives, Mathlib, `sorryAx`, `Classical.choice`, `Quot.sound` and `propext`. These statements describe the checked dependencies. The checker uses standard Lean and Python.

The input has one definition and 14 Lean core dependencies. [The previous two](scopes.md) each use 13 core declarations, and the additional name here is `Ne`, defined as negated equality. The geometric content resides in the formula. The three standalone statements were re-elaborated and matched against the stored bodies. The [mutation test](mutation.log) deletes the calibration clause in a temporary copy. Lean still elaborates it and the replay checker rejects the mismatch. This tests the identity of the statement.

The [source build](fresh-build.log) checks 17 modules, 65 new named theorems and 19 local definitions or abbreviations. The [axiom report](replay.log) covers all of them. The previous 9,829 proofs are preserved. The other added proof is [congrFun](extra.tsv) from Lean core. The complete proof inventory includes conditional lemmas with their hypotheses intact. The registration check constructs a term for the theorem's **whole type**, including those hypotheses, under a solution. It never converts a conditional theorem into an unconditional instance.

* [Local declarations and types](inventory.md)
* [Dependency counts by group](scopes.md)
* [Every theorem and its scope membership](proof-index.tsv)
* [All transitive dependencies as a graph](audit.json.gz)

## Rechecking

Use trusted archives and the build identified in [compiler.txt](compiler.txt). Unpack [Recovery.zip](Recovery.zip) for the five central results, [Phase.zip](Phase.zip) for the broader reduced proof graph, or [Rows.zip](Rows.zip) for propagation alone. From the extracted directory run `python3 -B run.py /absolute/path/to/lean`. These checks need no project objects.

In the full evidence package the following commands verify the reports and replay all sets from the stored terms.

```sh
ulimit -s 65520
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B recovery.py --lean /absolute/path/to/lean
python3 -B layers.py --lean /absolute/path/to/lean
python3 -B rows.py --lean /absolute/path/to/lean
python3 -B mutation.py /absolute/path/to/lean
```

Two separate source checks require the local project. Run `python3 -B replay.py` with the earlier objects at the paths in [lean_path.txt](lean_path.txt) to rebuild all new modules in a temporary directory. Run `bash history/refresh.sh` to query the compiled historical library again. The latter checks [the historical type dependencies](history/fast.txt) and [the axiom-free type candidates](history/targets.txt). The saved graphs also support offline verification by [inspect_types.py](history/inspect_types.py) and [axioms.py](history/axioms.py).
