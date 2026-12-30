# Compact dual · the modular proof

Start with [the datum](Datum.lean#L5), [selection](Selection.lean#L522), [the return equivalence](History.lean#L148) and [the constructed example](Response.lean#L17). The same ordered pair of tables supplies arithmetic, geometry and proposition records. A full comparison can run again after any finite history of comparisons, observations and recordings. On general inputs the proof works on occupied rows. The constructed example can run on the original names.

This is a separate development based on [the unique-closure checkpoint](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/b67a28a699def7b90fc5af28f4a0b5c19d781e89). Normal verification needs the files in this directory and the pinned Lean compiler. It does not read the older project or invoke Lake. The top level has 19 Lean files and 9,268 physical lines, including the loader and field tactic. The earlier proofs used by these files are included as 5,901 kernel declarations in [the support archive](support/terms.gz). Their proof terms are checked again.

## What has to survive a return?

A *row* lists the contacts of one name with every other name. Several names may describe the same row. [The row construction](Rows.lean#L49) obtains a carrier of the rows actually present, using codes supplied by the original frame. It transports both arguments and the output of both tables by the same correspondence. [Uniqueness](Rows.lean#L71) means that two such separated presentations have exactly one bijective correspondence respecting the original names. It preserves the unit and the two tables. This says nothing about the uniqueness of unrelated input carriers.

[The full comparison](Comparison.lean#L93) uses the original trial, productivity and saturated reading rules. Every trial reads the selected unit. On the original names, a productive answer exists [if and only if](Comparison.lean#L118) names with identical compact contact rows cannot be unequal. Constructively this is double negation of equality. On occupied rows we have actual equality, which suffices. No additional separation law is required of the input.

[Histories](History.lean#L22) allow any finite interleaving of three operations.

1. Write the current proposition on either table any finite number of times.
2. Take a productive full reply on the compact table and recompute the partner by duality.
3. Read the contact relation and a constant-row unit from either face, then observe both tables again.

The steps contain no test for agreement with the initial pair. [Agreement follows by induction](History.lean#L46). [At every endpoint](History.lean#L104), both tables verify the initial proposition precisely when it holds. The endpoint can itself restart and it records the original continuation rule. This proves a further step exists after every finite history. It does not choose an infinite sequence or require an increase in the number of states.

[The response condition](History.lean#L139) asks for an occupied-row presentation preserving the names on the scalar axis and carrying the two tables. It requires a real first reply, after which all finite endpoints record the continuation property. In the forward proof the scalar names are distinguished by the datum. In reverse, [one later record suffices](History.lean#L120) given the displayed correspondence and axis condition. Reading that record supplies the shared structure on the occupied rows. Pulling back the two tables gives the solution on the old names. The reverse lemma uses neither the original datum nor the forward continuation proof. The [equivalence](History.lean#L148) is for the exact relational sentence as written.

## The common arithmetic, geometry and recording rule

Write \(D(Q)\) for the named relational sentence, \(S(Q,e,K,L)\) for [the joint conclusion](Joint.lean#L19), and \(M_{K,L}(Z)\) for [a record of the full proposition](Fold.lean#L16) with verified readings on both tables at every finite recording endpoint. [The equivalence](Fold.lean#L40) is

\[
D(Q)\quad\Longleftrightarrow\quad
\exists e,K,L,\;
M_{K,L}\!\left(S(Q,e,K,L)\;\land\;
   \forall Z:\mathrm{Prop},\; Z\leftrightarrow M_{K,L}(Z)\right).
\]

**Forward.** The [selection criterion](Selection.lean#L288) supplies the tables and the distinguished axis. [The joint proof](Joint.lean#L72) keeps those particular tables, the same origin and the same unit throughout arithmetic, bit operations, point quadrance and line spread. It includes uniqueness for the observed ordered tables, the normalized scales and exponents, and transport of measurements between the admissible presentations. The two kernel readings use [one action](Selection.lean#L562) of the form \(a=b(1+z)^3\), with the exceptional reciprocal value handled explicitly.

**Reverse.** [Reading the record](Fold.lean#L21) does not assume the stored rule. The transitive dependency check on \(S\) excludes the named datum, `rax_solution` and `DistinctAxis`. It does include the rebuilding test, the marked geometry inside that test, and the concrete observation rule. [Recovery](Joint.lean#L116) uses scalar output uniqueness to distinguish names, reads a marked frame from one reconstructed entry and identifies the origin. It reconstructs the solution from the two kernel formulas. The proof does not invoke the forward selection criterion or the stored reobservation conclusion. The criterion then returns the original datum.

**One face.** [A separate equivalence](Joint.lean#L140) uses a table whose links give the input relation, a constant row naming the unit, one successful reconstruction at that row and a test on paired motions fixing the unit. The latter fixes every scalar on the unit axis. [The reconstruction predicate](Reconstruction.lean#L3621) includes a marked frame. Checking a single number in an otherwise arbitrary table would not supply that geometry.

**Existence.** [The direct construction](Construction.lean#L16) obtains a frame and its closed scalar axis from the constructed complexification. It applies the frame support theorem without first building the previous combined geometry report. Its dependency count falls from 3,024 for the earlier entry theorem to 2,088. [The original sentence has an instance](Construction.lean#L32) before either extension is imported. The universal return proof has no dependency on this example.

## Module boundaries

| Files | Role |
|---|---|
| [Datum](Datum.lean), [Foundations](Foundations.lean), [Selection](Selection.lean#L522) | Literal relational inputs, earlier checked proofs, selection, common unit and [restart](Selection.lean#L613) |
| [Arithmetic](Arithmetic.lean#L192), [Recording](Recording.lean#L23) | Scalar graphs, powers, bit operations, writing and reading propositions |
| [Signs](Signs.lean), [Geometry](Geometry.lean#L1808) | Signed pairings, point and line measurements, domain restrictions |
| [Opposites](Opposites.lean), [Reconstruction](Reconstruction.lean) | The common sign reversal and recovery from the rebuilt tables |
| [Witness](Witness.lean), [Construction](Construction.lean) | Constructed example with no field premise |
| [Joint](Joint.lean), [Fold](Fold.lean), [Model](Model.lean) | One pair for all results, reverse proof, recording of the recording rule, existence |
| [Rows](Rows.lean), [Comparison](Comparison.lean) | Occupied rows, their uniqueness and the productive trial on the compact table |
| [History](History.lean), [Response](Response.lean) | Arbitrary finite interleavings, recovery and the unconditional example |
| [ProofLoader](ProofLoader.lean), [audit driver](tools/Audit.lean) | Elaboration support and a separate replay in a new kernel |

Arithmetic imports selection. Geometry imports signs, which imports selection. Neither branch imports the other. They share scalar algebra already involved in selection. The construction imports neither branch. [The module inventory](source-map.tsv) locates the 481 extracted declarations in the earlier checkpoint.

## What is on the main line?

[The module map](verification/modules.tsv) counts actual imports and proof use. [The public index](verification/public.tsv) gives the source location of every named result. [The layer counts](verification/layers.tsv) add proof dependencies only once in the indicated order. The main selection result uses 2,824 declarations. Adding the arithmetic statement costs six more, since most scalar laws already enter selection. Adding geometry costs 183 more. The next substantial costs are construction and productive comparison.

The repeated-evaluation example uses 6,411 of the 6,444 declarations. The other 33 include distinct public conclusions such as [the single-entry criterion](Joint.lean#L140), the standalone arithmetic and measurement reports, row uniqueness, the joint selection and scale statements, and their dependencies. Keep those results separately accessible. The existential example does not state every one of them.

Only five named theorems sit outside **all** fifteen individual profiles. Two handle alias substitution and naming in scalar multiplication. Three provide the simpler joint record, its equivalence and a model. Those five have independent uses and remain checked by the union replay. The [older checkpoint](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/b67a28a699def7b90fc5af28f4a0b5c19d781e89) retains the exploratory histories, counterexamples and proof-search investigations. No file there has been removed.

## What was checked

Each row below was replayed from its own empty environment at trust level zero. Counts overlap. The [complete table](verification/profiles.tsv) includes the separate construction, existence, single-entry, reversal and model results.

| Result | Declarations | Theorems |
|---|---:|---:|
| Selection and restart | 2,824 | 2,266 |
| Arithmetic | 2,716 | 2,181 |
| Geometry | 2,871 | 2,310 |
| Direct witness | 2,088 | 1,451 |
| Original sentence has an instance | 4,063 | 3,067 |
| Recover the solution and distinguished axis | 699 | 499 |
| Equivalence including the recorded rule | 3,260 | 2,627 |
| One example carrying the datum and return equivalence | 4,632 | 3,544 |
| Occupied rows and uniqueness | 2,662 | 2,136 |
| Productive comparison | 4,471 | 3,493 |
| Mixed histories and restart | 5,031 | 3,957 |
| Recovery from a later record | 775 | 523 |
| Equivalence with continued response | 5,052 | 3,975 |
| Constructed example with continued response | 6,411 | 4,891 |
| Union of all 527 named inputs | 6,444 | 4,919 |

The combined check also regenerated 80 additional recursors. It rejected a corrupted proof of existence. The driver instantiated [the writing theorem](Fold.lean#L26) with all 4,919 theorem types and their proofs, including the writing theorem itself. It checked that the target referred to the unchanged proposition and exactly the two tables of the solution. A joint record includes both the nested record and the rule for verified readings. [The unconditional witness](Model.lean#L24) has the same recording law for every proposition.

**Scope of the foundational claim.** No proof in the audited closure depends on an axiom, a quotient primitive, Mathlib or a ZFC import. The check still relies on Lean's kernel and rules of type theory. The 4,426 theorems with at least one proposition argument retain those hypotheses inside the recorded theorem. Of all 4,919 theorems, 493 have no proposition arguments and thirteen have no outer binders at all. The last group includes the existence theorem. The equivalence for a general relation binds only a carrier and a relation.

The result proves internal recording and recovery for the stated datum. It does not establish a decision procedure for all truth, an identification with an externally defined complete complex field, or uniqueness of all possible carriers. The previous proof-search completeness questions are outside this proof. Recording an implication preserves its hypotheses. It cannot supply a proof of a missing premise.

## Verification

Use Python 3.11 or later and the pinned Lean 4.29.1 compiler for Apple silicon. Set `MODULAR_LEAN` to the exact executable if it is outside the default manual toolchain directory. The serialized terms are compiler-specific. [The verifier](check.py) checks the executable and archive digests. It runs one compiler at a time, disables asynchronous elaboration, uses a 9,536 MiB allocation limit and monitors resident memory and overlapping Lean jobs. The sampled memory guard needs process-list access.

```sh
python3 -B check.py --fresh
python3 -B check.py --inventory
python3 -B check.py --show hs_response_exists
python3 -B test_audit.py
```

The first command recompiles all chapters and runs the empty-kernel checks. The two inspection commands read the pinned results without invoking Lean. The tests include rejecting a hidden solution in the stored predicate, a new existence premise, a missing proof and a dependency on the forward proof in the reverse direction.

[The inventory](verification/inventory.tsv) contains declaration IDs, direct dependencies, result groups and propositional arguments. [The compressed ledger](verification/kernel.json.gz) preserves the type text and binder analysis. [Totals and hashes](verification/totals.json) allow the saved audit to reject drift. The optional `--refresh` switch writes updated evidence only after a full verification.

For provenance, [the extraction script](tools/extract.py) checks the copied proof blocks against the pinned Git revision. [The archive builder](tools/pack.py) regenerates the compact proof data from the prior orbit archive. Only these two provenance operations need the original repository and its sibling files. The normal proof check uses the included support data directly.
