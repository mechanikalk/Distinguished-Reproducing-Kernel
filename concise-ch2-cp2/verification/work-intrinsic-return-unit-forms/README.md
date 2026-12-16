# Two polarities of the same returned tables

Start with [the complete input D(Q)](prior/ReturnSingleInput.lean#L8), [the theorem on the original names](ReturnUnitDual.lean#L125) and [the readings on a common chart](ReturnUnitSynthesis.lean#L53). This separate development keeps the input and the preceding 12,195 audited declarations unchanged.

## What comes from the input

Fix a type X and a contact relation Q on X. The two theorems above and the [polar-line measurement theorem](ReturnUnitSpread.lean#L208) each take a single mathematical premise, D(Q). The frame, marked unit, chart, arithmetic and solution tables are obtained inside the proofs. The same proofs work when different names have identical comparison rows.

D(Q) itself demands a frame, axis tests, a shift, a turn and a return condition quantified over paired actions. In particular, the existential quantifiers in its statement impose obligations on Q. The proof for an arbitrary Q begins there. The separate constructed example `sgl_exists` proves that at least one such relation exists. The earlier example `sgl_failure` shows a frame and growth can hold while D(Q) fails.

## How the second contact relation is found

Two names have the same row if they give the same contact answers against every name. A self-bridge relates names in both directions, covers the whole carrier on both sides, and preserves and reflects every contact.

1. [Consider total relations M](ReturnUnitCenterBase.lean#L51) that preserve contacts in one direction and commute on rows with every self-bridge. This defines a class to study. It makes no demand that every symmetry belong to that class.
2. [Take the members moving at least one row](ReturnUnitOpposite.lean#L53). Put N(y,z) when one of them takes y to z. Define Qᵛ(x,y) by the existence of z satisfying N(y,z) and Q(x,z). The definition uses no marks, coordinates, arithmetic or equality. Its entire dependency graph has 14 declarations. The proof of its properties uses D(Q) and equality.
3. [Classify the maps on rows](ReturnUnitOpposite.lean#L63). Under D(Q), identity and negation are the only actions on rows in this class, and both occur. Thus N is precisely the recovered negation, and in the recovered coordinates Qᵛ(x,y) reads Q(x,−y).
4. [Apply the construction twice](ReturnUnitDual.lean#L125). Qᵛ satisfies D, differs from Q, has exactly the same self-bridges and gives the same solution predicate for every e, K, L. The second application returns every original contact.

[The converse](ReturnUnitDual.lean#L112) fixes a unit e and an ordered pair of tables K, L solving Q. For every relation R on the same carrier,

```lean
rf_solution R e K L ↔ Equivalent R Q ∨ Equivalent R (mg_other Q)
```

Here `Equivalent` means agreement at every pair of names. The two relations can also be [read from the tables](ReturnUnitLinks.lean#L144) as their two contact relations, in one order or the other. The unit and the ordered tables stay fixed. This does not imply uniqueness of the tables across all solutions or uniqueness of the underlying field.

## Why the constraints work together

[The counterexample](ReturnUnitCommutation.lean#L276) fixes the unit shell and negates the other shells. It preserves norms, is an involution on rows and commutes with every pairing isometry. Yet it fails the required homogeneity on the marked line.

[Preserving contacts as well](ReturnUnitCentralNorm.lean#L40) couples the shells. The action must be a common scalar a with a·a* = e. [Conjugation](ReturnUnitMirror.lean#L74) is itself a self-bridge. Commuting with it [forces a* = a](ReturnUnitCenter.lean#L55). Hence a² = e, which gives [the two recovered signs](ReturnUnitSigns.lean#L33). Involutivity follows.

The [response rule](ReturnUnitResponse.lean#L52) moves one argument of the pairing and adds the recovered unit. For this rule the [two responses](ReturnUnitSelected.lean#L51) are exactly e + h and e − h, with h the common pairing. On one chart the original first table reads (e + h)³ and the second reads the total reciprocal of (e − h)³. The total reciprocal sends zero to zero. The classification concerns the specified response rule. It does not classify arbitrary functions of h.

## What the measurements determine

[Projective readings](ReturnUnitGeometry.lean#L383) give quadrance q and a complementary fraction t with q + t = e. They are unchanged by live rescaling and exist exactly for non-null representatives. The [exterior construction](ReturnUnitSpread.lean#L208) gives the corresponding polar-line spread using the pole and the exterior pairing.

On the compact side every nonzero vector is [non-null](ReturnUnitCone.lean#L81). On the indefinite side each positive line has a [unique representative](ReturnUnitCone.lean#L192) with first coordinate e. The vector (e,e,0) is [null](ReturnUnitCone.lean#L135). The vector (0,e,0) [has a reading](ReturnUnitCone.lean#L232) but has negative diagonal and admits no such normalization. This separates the domain of the formula from the positive part used for hyperbolic points.

With n = ⟨x,x⟩ the origin test satisfies t(e ± n) = e and q = t(±n). At a [fixed sign](ReturnUnitRadial.lean#L95) the readings determine n. For n ≠ 0 the two signs [cannot give the same reading](ReturnUnitRadial.lean#L106) at x. On the indefinite side the [unit sphere](ReturnUnitBall.lean#L82) is exactly where the origin test fails. The [open ball](ReturnUnitBall.lean#L102) is exactly where the test has a reading whose t is a norm square.

## Proof audit

| Independently replayed proof data | Submitted declarations | Theorems | Additional recursors |
|---|---:|---:|---:|
| [Reduced](pure-kernel.log) including all new results | 2,872 | 2,335 | 28 |
| [Larger selection without field models](direct-kernel.log) | 9,121 | 7,186 | 83 |
| [Cumulative](independent.log) including existence examples | 12,463 | 9,728 | 106 |

The sets overlap. Each replay starts from an empty Lean kernel environment at trust level zero and tests the rejection of a corrupted proof. The submitted declarations use no Mathlib, extra axioms, quotient primitives, `propext`, `Classical.choice` or `sorryAx`. The reduced proof data also omit `Nat`, `Bool` and both field models. The larger selections include older natural-number and Boolean constructions. Lean's inference rules and kernel remain the basis of the checks. The checking programs themselves use ordinary Lean and Python.

* The [fresh build](fresh-build.log) rebuilt all 26 local modules and reproduced the saved results. The [axiom log](replay.log) checks the 233 new named theorems, 33 definitions and one abbreviation.
* [Proof scopes](scopes.md) separates the input dependencies, individual results, and the three replays. The [local inventory](inventory.md) links to all new declarations and states their full types. The [theorem index](proof-index.tsv) and [dependency graph](audit.json.gz) cover the cumulative package.
* The [historical comparison](signature-check.tsv) leaves 2,435 of 7,343 earlier entries unresolved. These count correspondence questions, including generated names. They do not count missing axioms or establish that all earlier propositions have been recovered.

## Recording and the remaining question

The cumulative replay checks arbitrary recording chains and paired memberships for every one of the 9,728 theorem statements, including the recording rule. Those statements retain their hypotheses. The earlier result `pure_strength`, included in the reduced proof data, gives the precise limit for any P.

```lean
(∃ e K L, rf_solution Q e K L ∧ pure_record K (pure_record L P)) ↔
  Concise.ContactInput.datum Q ∧ P
```

For the datum itself, the solution recovers the full condition. For an arbitrary P, writing a record still needs a proof of P. This leaves open the derivation of D(Q) from a weaker principle of exact reproduction and growth, and the unique selection of completed analytic CH²/CP². No four-family exhaustiveness argument is used for the new classification.

## Rechecking


Use the exact Lean build in [compiler.txt](compiler.txt) for the native proof data. Work with a trusted copy. The two archives can be checked without the project build.

* [Polarity.zip](Polarity.zip) contains only the reduced proof data, runner, statement and selected sources. Unpack it in a new directory and run `python3 -B run.py /absolute/path/to/lean` there.
* In the full archive run the following commands. They check saved evidence, replay the cumulative terms independently and re-extract and verify both smaller dependency sets.

```sh
ulimit -s 65520
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B layers.py --lean /absolute/path/to/lean
```

The full [source build](replay.py) is distinct from proof replay. Run `python3 -B replay.py` from the separate development with the earlier project objects at the locations recorded in `lean_path.txt`. It recompiles the local modules in a temporary directory, checks axiom lists, rebuilds the dependency graph and compares all results with the saved audit. The two native replays do not read those locations.
