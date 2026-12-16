# What the formal return datum says

[Full sentence with six named clauses](ReturnLanguageSentence.lean#L9) · [Short table condition](ReturnLanguageTable.lean#L7) · [Two-step proof](ReturnLanguageDatum.lean#L43) · [Growth counterexample](ReturnLanguageGap.lean#L38)

## In the language of a table

Suppose \(K(x,y,z)\) means that cell \((x,y)\) has label \(z\). When \(K\) already passes the project's whole-comparison test, **one more condition** is equivalent to the formal return datum on its incidence relation.

1. Some row \(o\) has a constant label \(e\).
2. For every cell \(K(x,y,d)\), there are points \(a,b,s,t,u\) with
\[
 K(a,b,s)\ \land\ K(b,a,t)\ \land\ K(s,t,u)\ \land\ K(d,e,u)
 \ \land\ (x=y\ \Rightarrow\ a=b).
\]

For a single-valued table the second line reads
\[
 \forall x,y\;\exists a,b,\quad
 K\big(K(a,b),K(b,a)\big)=K\big(K(x,y),e\big)
 \quad\land\quad(x=y\Rightarrow a=b).
\]
Read an old label against the unit. The same result must occur by comparing the labels of a cell and its reverse. A diagonal input must permit a diagonal witness. The witnesses can depend on the old cell. This imposes no global choice of witnesses. The test also does not require them to be new points.

[Lean proves the equivalence](ReturnLanguageLaw.lean#L51) **under whole comparison**. Whole comparison means that for each collection of triples, the table meets it exactly when every full reply meets it, and the table is contained in it exactly when every full reply is contained in it. Full replies use the existing productive reconstruction trials of the project. Thus whole comparison carries substantial mathematical content. For arbitrary supplied tables, [the complete formula](ReturnLanguageExact.lean#L39) checks the incidence sentence with marks and verifies every cell against the recovered compact table. It is equivalent to `ir_table` even with duplicate point names.

The table's relation \(\operatorname{Links}(K)(x,y)\) holds when either \((x,y)\) or \((y,x)\) has a label which itself indexes a constant row. On the returning compact chart this says the compact comparison vanishes. The table contains more information than those incidences. In particular, among valid marks for the same incidence relation, [two compact tables agree exactly when their units agree](ReturnLanguageExact.lean#L51).

## In the language of a single relation

Let \(Q\) be a binary relation on a type of points. The Lean predicate is
\[
 \mathrm{ir\_datum}(Q) \;:=\; \exists e,o,\;
      \mathrm{ir\_base}(Q,e,o)\land \mathrm{sc\_cycle}(Q,e,o).
\]
The two-step formula below spells out the quantifiers that matter for reproduction. The [standalone sentence](ReturnLanguageSentence.lean) gives an equivalent formulation quantifying only over points, with no explicit imports. The [proof by reflexivity](ReturnLanguageDatum.lean#L37) checks this readable rendering against the previous structured sentence. The proof of equivalence with the return datum uses the earlier geometric argument.

* Write \(R(k,x)\) if \(k=x\) or the two points have no common outgoing neighbor. Write \(x\sim y\) if their full outgoing rows agree. The direction of \(k\) consists of the \(x\) with \(R(k,z)\) and \(z\sim x\) for some \(z\).
* A point \(x\) is quiet against \(k\) if its row misses every \(t\) with \(R(k,t)\). It is live if its row cannot be empty.
* A parallel motion has an output for each input and a preimage for each output. It preserves and reflects agreement of rows on each live radial test. A paired motion \((M,N)\) consists of two total, onto, direction-preserving relations satisfying \(Q(x,y)\leftrightarrow Q(u,v)\) whenever \(M(x,u)\) and \(N(y,v)\).

### The base

The same \(e,o\) must work throughout.

1. \(Q\) is symmetric and the row at \(o\) is empty.
2. A parallel shift takes \(a\) to \(o\) and \(o\) to \(e\) for some \(a\) incident to \(e\). For every \(x\) there is a parallel motion taking \(o,e\) to \(x,y\), where the shift takes \(x\) to \(y\).
3. Every point can be carried into the direction of \(e\) by a total, onto relation preserving all paired readings. For a paired motion \((M,N)\) the reading of \(x,y\) is \(\exists t,\; M(y,t)\land Q(x,t)\).
4. For every \(x\), either a radial test at \(e\) meets its row or it is quiet against \(e\). The disjunction is part of the formal condition in constructive logic.

### The common return

Start with the quiet points of \(e\) and one application of each candidate motion. Each step takes the union of the quiet points of all live points in the previous set and appends one application of each motion to its own path. The original definition uses closure under this simultaneous update. It requires a stage containing \(e\), consisting only of points in its direction, at which all radial targets are reproduced in every paired frame.

[Two steps suffice](ReturnLanguageDatum.lean#L65). Given the base, the exact equivalent conditions are

* A point lies in the direction of \(e\) precisely when it is quiet against some live point quiet against \(e\).
* For each \(a\) with \(R(e,a)\), either \(a=o\) or there is a paired motion \((M,N)\) such that for **every** paired frame \((U,V)\) and **every** point \(b\),
\[
 U(a,b)\ \longleftrightarrow\
 \exists t,u,v,\quad U(e,t)\land M(t,u)\land M(u,v)\land v\sim b .
\]

The same \(M\) works in every frame for that target. Two is a sufficient common length. The theorem does not require all successful runs to have length two.

## Growth and the limit of the result

[The counterexample](ReturnLanguageGap.lean#L38) has whole comparison, compact and hyperbolic partner tables, the product identities, continuing history and strict growth. Every full reply agrees entry by entry and satisfies the expansion rule. For each inhabited finite batch, all old entries survive and a new diagonal label appears. Yet the thermal response at \(3,2\) is missing at the unit. No choice of marks can satisfy the incidence sentence on this table's links.

[The stronger extension law](ReturnLanguageLaw.lean#L57) is equivalent to the short cell condition under whole comparison. It extends every inhabited finite batch, including its old outputs. It requires a fresh bounding diagonal and storage of *every ordered pair of old outputs* at a fresh row, with distinct pairs distinguished by rows. The two cells between that row and the bound reproduce the comparison probes and both orders of the old pair. This supplies a precise possible meaning for preserving relationships through new relationships. The counterexample shows why the particular weaker expansion law alone does not supply this stronger requirement. Whether the proposed informal principle includes the stronger requirement is an interpretation question.

## What can be read using points alone

The [formulas](point-formulas.json) have only \(Q\) or \(K\) and equality as atomic predicates. Each quantifier ranges over points. There are 25 expanded formulas, including the three sentences. A free point gives the unit for the operations. The following agreements hold for every pair of marks passing the six clauses, including inputs with duplicate names.

* [Addition](ReturnLanguageSum.lean) uses comparisons on a grid. [Scaling](ReturnLanguageScale.lean) uses the trace of a motion and allows every name for its output row. [Multiplication and pairing](ReturnLanguageArithmetic.lean) follow. Multiplying on the axis is exact because those rows have unique names.
* [Subtraction, inverse, conjugation and the two forms](ReturnLanguageForms.lean) give the [compact cube and reciprocal hyperbolic cube](ReturnLanguageDual.lean). Powers at each fixed natural exponent follow by induction. This family uses an external natural index. The formula check makes no claim of a single first-order formula for a variable exponent.
* [Quadrance and spread for both signs](ReturnLanguageMeasure.lean#L64) agree with the previous projective readings, including the requirement of an invertible denominator.
* [Idempotents are exactly the two marks](ReturnLanguageLogicMeaning.lean#L39). The [Boolean gates](ReturnLanguageLogic.lean) agree with the chart gates. The [reading theorem](ReturnLanguageLogicMeaning.lean#L59) gives a bit for \(P\) exactly when \(P\lor\neg P\) holds.
* [Reconstruction](ReturnLanguageExact.lean#L62) preserves both signed tables and the readings on the compact table. [Recording](ReturnLanguageSolution.lean#L36) includes the original and rebuilt sentences, the translation rules, both signs, compact readings and the recording rule itself at every finite depth. It uses proofs of the recorded propositions. It does not justify Lean's type theory or prove all propositions decidable.
* [The constructed example](ReturnLanguageSolution.lean#L69) witnesses the sentence unconditionally. [The general result](ReturnLanguageSolution.lean#L56) recovers a separated chart, the short table test and the paired operator condition. Uniqueness of a complete complex analytic model remains open.

## Verification

[Inventory](language-inventory.md) · [Structured input definitions](language-inputs.md) · [Audit](language-audit.json) · [Source](language-input.txt) · [Replay log](language-replay.log)

All 52 theorems and 27 definitions in these 17 modules have empty axiom lists. The general results reach 5,697 declarations, including 4,340 theorems, without a field model. The two-step equivalence reaches only 188 declarations, including 105 theorems. The two standalone sentences together use 13 core logical declarations in addition to their own names.

Two fresh Lean 4.29.1 runs, including one from a clean copy with the same parent installation, gave identical formula trees, combined inputs, logs and audit reports. Each replay submitted 15,473 declarations including 11,492 proofs, regenerated 250 recursors and checked 15,723 declarations in an empty kernel environment at trust level zero. The replay rejected a corrupted proof and verified the recording checks for all 11,492 proofs. The intrinsic closure contains no Mathlib, Drk, opaque declarations, quotient primitives, placeholders, `propext`, `Classical.choice` or `Quot.sound`. This checks dependencies within Lean's type theory.

The [formula checker](PointCheck.inc) unfolds the Lean definitions and rejects unrecognized symbols and nonpoint binders. The [offline validator](point_formula.py) checks arity and scope. Index zero denotes the innermost bound variable. Parameters in open formulas occupy the enclosing slots in reverse order. The readable input expands to the same 32,602-node tree as the previous sentence, of quantifier rank 26. The cell condition has 26 nodes and requires whole comparison for its interpretation as return. The [standalone binary](ReturnLanguageSentence.lean) and [ternary](ReturnLanguageTable.lean) files each compile with the default initialization alone.

Run the portable checks from this folder.

```sh
python3 -B check_language.py
```

To repeat the combined kernel replay on this installation with the compiled parent modules in [lean_path.txt](lean_path.txt), run

```sh
ulimit -s 65520
python3 -B replay_language.py
```

The [parent archive](ReturnFocus.zip) is pinned by SHA-256. The two supplements include separate instructions.

## Unfinished historical obligations

The [historical ledger](language-history.json) retains 4,908 out of 7,343 statements. The 2,435 open items comprise 2,271 with dependencies in their types, 153 filtered helpers, nine open repairs and two direct search statements. The supplements overlap this ledger and do not count any new unconditional recoveries.

* [Literal equality](legacy/README.md) reduces the outstanding failed-list test to cases with a listed implication that has no literal equality representation on any small type. The five named helpers still come with replacement conditions and other tests, including the strength of double negation elimination.
* [Historical search](types/README.md) reduces five signatures to a common-intersection question on either of two constructed charts. Every finite intersection is inhabited. The whole intersection remains open. This comparison involves selected Mathlib and Drk declarations. Its larger historical check also uses `propext` and `Quot.sound`. These dependencies are confined to the historical work.
