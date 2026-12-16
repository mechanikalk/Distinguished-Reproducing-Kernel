# What follows from the return datum?

[Standalone statement](ReturnEntryInput.lean#L8) · [Two faces](ReturnEntrySummary.lean#L38) · [Full recovery](ReturnEntrySummary.lean#L67) · [Proof dependencies](scopes.md) · [Proof index](proof-index.tsv)

The main recovery theorem takes one mathematical premise, `Concise.ReturnInput.datum Q`, on a binary relation \(Q\) over a type \(X\). The [same input](ReturnEntrySummary.lean#L35) unfolds to the modular version by reflexivity. The modular version is [equivalent](ReturnEntryDatum.lean#L58) to the predecessor's `pmx_datum`. This copy keeps the earlier class of admissible tables.

## What the premise says

The standalone file contains a single definition. Its local names make the conditions visible. It uses Lean's logical language, with no project imports, scalar type, arithmetic operations, dimension, classification of symmetric spaces, assigned kernel, temperature law or physical scale. In the modular presentation the input reaches 15 project definitions, down from 17. Both presentations reach exactly 13 Lean declarations from the logical core.

* The incidence relation is symmetric. There must be a reference \(e\), a candidate origin \(o\) and a total, onto displacement \(M\) carrying \(o\) to \(e\). It preserves agreement on readings in occupied directions. Each step meets a reference contact or moves to a point with a radial contact.
* A transverse direction is silent on the reference axis and admits a turn to the reference. The frame requires a radial restoration test with unique output, and turns that can be shared by specified contacts. These are substantial geometric requirements.
* Some entry on the reference row differs from its transpose. Some simultaneous probe gives a positive reading at the reference diagonal.
* For each simultaneous motion, readings on that row must agree before and after motion, with the same probes. The [extension theorem](ReturnEntryDatum.lean#L67) gives agreement everywhere, even for admissible pairs of different row and column motions. Merely moving the probes along with the table gives a [weaker statement](ReturnEntryOne.lean#L74).

These conditions are simultaneous. The proof does not derive the entire frame from the sentence “preserve old relations and produce new ones.” The [growth counterexample](ReturnEntryFailure.lean#L36) satisfies the frame and admits strictly increasing finite induced tables with all old entries preserved and new positive contacts. It fails the final clause. This is a counterexample to dropping that clause for this precise growth condition.

## One comparison and two faces

Write \(B_e(x,y)=t\) when \(t\) lies on the reference axis and every allowed probe sees the same outcome at \((x,y)\) and \((e,t)\). A probe applies its row action before asking the incidence question. The [profile](ReturnEntryValue.lean#L37) is the coarsest way of comparing cells that respects the incidence bit and repeated row probes. The [normalization theorem](ReturnEntryKernel.lean#L83) proves existence and uniqueness on the original labels already under weaker conditions. No selection of a representative by choice is needed.

With the full datum, let \(a\) be the unique additive opposite of \(e\). For the selected reference the [two incidence tables](ReturnEntryLevels.lean#L49) are exactly

\[
  \operatorname{Links}(K)(x,y)\ \Longleftrightarrow\ B_e(x,y)=a,\qquad
  \operatorname{Links}(L)(x,y)\ \Longleftrightarrow\ B_e(x,y)=e.
\]

Their levels are distinct and disjoint. Each face [reproduces](ReturnEntryFaces.lean#L70) the same normalized comparison, cell by cell. Setting \(P(x,y)\) equal to the negative unit level, the projective pairing of \(x,y\) in \(P\) is \(B_e(y,x)\). The reversal of arguments matters. In the skew plane model \(B_e(x,y)\) has first coordinate \(h(x,y)^*\).

The [full formulas](ReturnEntryCubic.lean#L40) use the projective arithmetic of \(P\). With \(b=B_e(y,x)\), the compact value is \((e+b)^3\). The partner is the inverse of \((e-b)^3\), returning zero at the zero branch. The [converse](ReturnEntryClosure.lean#L58) characterizes all ordered output pairs at the given eligible reference up to pointwise agreement. Neither global uniqueness of the input nor selection of the completed analytic complex field has been established.

## Arithmetic, selection and existence

On the original axis the product is [two evaluations](ReturnEntryProduct.lean#L36),

\[
 ab=B_e(B_e(a,e),b).
\]

The [addition rule](ReturnEntryPlus.lean#L70) uses this product and the normalized displacement \(S\). If \(a=o\), the result is \(b\). Otherwise solve \(at=b\) and return \(a S(t)\), with \(S(t)=e+t\) on the recovered chart. The [comparison with both chart operations](ReturnEntryArithmetic.lean#L46) takes only the modular datum. The proof graph for this theorem uses neither Lean naturals nor Booleans. The full recovery theorem includes the chart, point logic, a uniform unit there, two-sided inverses off zero, radial square roots, a phase, growth of the recorded history, common quadrance and spread, and the stated temperature response at 3/2. It uses natural numbers and Booleans for other parts of the construction. There is no claim of a physical unit length or a cosmological cycle.

The [skew plane test](ReturnEntrySelection.lean#L40) proves an equivalence with commutative scalar multiplication **within the indicated class of models**. An asymmetric cell invariant under every paired action already suffices there. The abstract recovery proof uses no such class hypothesis. The [existence theorem](ReturnEntrySummary.lean#L116) supplies a table with no hypothesis, using a constructed field. That separate construction does not show that the field was itself generated by the initially empty table.

## Reading the audit

* The [recovery proof](ReturnEntrySummary.lean#L67) depends transitively on 5,837 theorem declarations, including itself. Neither the constructed field nor the skew model comparison occurs there. The [proof index](proof-index.tsv) lists every checked theorem, the original printed type, and its occurrence in the main dependency closures. The 8,765 theorem count includes independent examples, infrastructure and conditional results.
* The [recording law](ReturnEntryClosure.lean#L39) includes the original datum, both returned data, the same two output tables and the reading rule. At any two depths in a solution, recording \(P\) is equivalent to \(P\). The [membership theorem](ReturnEntryTower.lean#L95) makes the premise explicit. Recording a proved implication preserves its hypotheses. It cannot supply a missing proof of its antecedent.
* The [replay](replay-input.txt) checks the module imports, gathers dependencies of types and bodies, and rebuilds the declarations in an initially empty Lean kernel environment at trust level zero. It checks new declarations against the original terms and types and rejects a deliberately invalid proof. It excludes Mathlib, project axiom files on the exclusion list, unsafe and partial constants, quotient primitives, admitted proofs and axiom dependencies including `propext`, `Classical.choice` and `Quot.sound`. It creates a separate theorem for each paired recording and checks the premise, both depths, both faces and the proposition recorded.
* The [log](replay.log) and [graph](audit.json.gz) cover 11,353 submitted declarations plus 106 generated recursors. All 8,623 prior theorems remain. The 142 additional proofs comprise 139 local theorems and three pre-existing norm lemmas now used by the proof graph. The 44 local files contain 11 definitions in addition to the theorems. The [inventory](inventory.md) gives their individual types.
* The [historical ledger](signature-check.tsv) retains 2,435 unresolved comparisons among 7,343 older names. It screens printed statements. It does not establish semantic inequivalence, nor does each row represent an independent mathematical assumption.
* The replay verifies formal proofs within Lean's type theory. It takes the kernel rules, universe and inductive mechanisms and logical language as the checking framework. It does not derive that framework or the consistency of its own checker.

## Rechecking

The standalone statement needs only Lean 4.29.1. Run `lean ReturnEntryInput.lean`. To check saved evidence and the manifest without a Lean installation, use `python3 -B check.py`. The archive includes the local sources, checker, inventories and evidence. A live replay of the whole development needs the toolchain and predecessor objects indicated in `lean.sh` and `lean_path.txt`. To rebuild the local modules in a temporary directory and replay, run

```sh
ulimit -s 65520
python3 -B replay.py
python3 -B check.py
```

The `--built` option on the replay script reuses the local objects. The offline check verifies saved evidence only.
