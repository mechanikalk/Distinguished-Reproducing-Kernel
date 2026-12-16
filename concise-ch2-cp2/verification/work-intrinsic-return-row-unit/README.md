# Selecting the unit from contacts

The relation $Q$ records which labels are in contact. Two labels agree as rows when they give the same answers against every label. The [new starting sentence](UnitInput.lean) keeps the symmetry, shift, transverse turn, contact split, distinguishing phase, repeated motions, commuting squares and cyclic paths of the [earlier sentence](prior/ReturnRowInput.lean). It deletes exactly one conjunct.

$$
Q(a,e)\ \Longrightarrow\ \exists b,\ H(a,b)\land H(b,e).
$$

The reference $e$ can be any row that has a contact. A normalized mark must pass a test that makes no mention of this reference.

## The theorem in terms of the table

Call $n$ an opposite of $x$ if their intrinsic sum has an empty contact row. This can be tested with [shiftBy](prior/TransportInput.lean), which uses the contacts alone. Write $U_Q$ for the following test.

$$
 U_Q(x)\quad\Longleftrightarrow\quad Q(x,x)
 \ \lor\ \exists n,\ n\text{ is opposite to }x\ \land\ Q(n,x).
$$

[The recognition theorem](UnitMeasure.lean) and [the return theorem](UnitReturn.lean) prove the following for every relation satisfying the new starting sentence.

* A row supports the old normalized construction exactly when it passes $U_Q$. In the scalar arithmetic of any normalized mark $e$, this says $h_e(x,x)=1$.
* All such rows form a single orbit of symmetries of the whole contact table. On the positive scalar ray there is precisely one such row. The doubled unit is a possible starting reference and fails $U_Q$.
* A normalized solution at $x$ is equivalent to the new sentence, $U_Q(x)$, and the relational readings at $x$. At a fixed unit row the two graphs are unique entry by entry.

The [symmetry theorem](UnitFamily.lean) also compares any two normalized solutions on the same $Q$. It produces one contact-preserving and contact-reflecting correspondence $V$ carrying the first mark to the second. For corresponding labels $x\mapsto a$, $y\mapsto b$ and $z\mapsto c$, it simultaneously gives

$$
 K(x,y,z)\ \longleftrightarrow\ K'(a,b,c),\qquad
 L(x,y,z)\ \longleftrightarrow\ L'(a,b,c).
$$

The output label moves with both inputs. A correspondence is total in both directions and can relate repeated names of the same row. The [transport proof](UnitCarry.lean) works even between two different presentations with such a correspondence. It also carries the recovered operations and the comparison $h$.

## How the mark is selected

1. [The origin](UnitOrigin.lean) is proved blank without a period assumption. Take a label $k$ arriving there under the shift. The contact split forces $Q(k,e)$ and puts $k$ on the axis through $e$.
2. The remaining two-step test supplies paired motions $H,J$ and an intermediate label $i$ with $H(e,i)$ and $H(i,k)$. The new mark is $i$. Its existence follows before the use of a scalar field.
3. [Contact symmetry and cyclicity](UnitPeriod.lean) force the return at $i$. In row notation, $Jk$ contacts $i$ and $J^2 k$ contacts $k$. On the axis a common contact identifies a row, so $J^2 k\sim e$. The [cyclic path argument](UnitCore.lean) shows $H$ and the inverse partner of $H$ commute on rows. The motion $JH$ takes $i$ to $Jk$ and its square fixes $i$. Faithfulness transfers the conclusion to every admissible motion reaching the axial contact from $i$.
4. Move the starting shift by [entering through the inverse partner and leaving through the forward motion](UnitShift.lean). Move the [transverse turn](UnitTurn.lean) and the [cyclic paths](UnitPhase.lean) together. The [grid proof](UnitGrid.lean) recovers literal return endpoints even when a row has several names.
5. The [selection theorem](UnitSelect.lean) obtains the old marked data at $i$, with the same relation and blank row. The earlier and new sentences are therefore equivalent **after quantifying over marks**. [Every nonblank row can start](UnitFree.lean). The [doubled unit](UnitDouble.lean) proves that retaining the old starting name would be too strong.

Several proofs in UnitCore and UnitOrigin specialize earlier row arguments to the reduced hypothesis. Their declarations are checked again so that no invocation of a theorem requiring the old period test is hidden in the change of hypotheses.

## Scope and checks

The unit is an internal geometric scale. The argument uses no thermodynamics or physical units. Nothing here identifies a number of metres or derives the remaining shift, turn, repeated-motion, phase or cyclicity requirements from bare growth and reproduction. For a fixed relation the normalized tables are unique up to a relabeling of the entire table. [Two inhabited examples](UnitModels.lean) still disagree about whether one compact reading can give the doubled unit. This leaves determination of the relation, the scalar completion and full analytic CH²/CP² selection open.

Read the proof in [one Lean module](review/Unit.lean), beginning with the [period argument](review/Unit.lean#L482) and the [selection theorem](review/Unit.lean#L718). The module is generated by [review.py](review.py) from the same sources, with shared imports and a single namespace header. The [main theorem](UnitReturn.lean#L62) starts from the reduced input and joins the selection with both readings, the internal real and complex scalar description and recording along arbitrary finite chains.

The [declaration inventory](Inventory.md) contains all 75 local theorems and six definitions from 19 modules. Ten auxiliary pattern matching definitions are also in the cumulative graph. The [full index](proof-index.tsv) gives owners, types and dependency scopes. The [premise audit](premises.tsv) distinguishes outer mathematical hypotheses from statement parameters.

| Scope | Declarations | Theorems |
|---|---:|---:|
| Period at the new mark | 153 | 88 |
| [Normalization and both implications](Normalization.zip) | 207 | 129 |
| [Unit recognition, transport and return](Recovery.zip) | 940 | 725 |
| [Cumulative independent replay](independent.log) | 13,858 | 10,904 |

Scopes overlap. The second archive includes one extra registration theorem beyond the direct graph. The period graph contains none of the old marked, grid or normalized row predicates. The normalization graph contains the old definitions as targets and for the reverse implication. It contains no recovered addition, multiplication, comparison, kernel, order, model arithmetic or solution predicate. The cumulative graph retains all 13,767 predecessor declarations with their prior owner, kind, type and dependency edges.

The independent replay starts with an empty Lean kernel environment at trust level zero and checks the submitted terms and 107 additional recursors. The graph has no axioms, unsafe or partial declarations, quotient primitive, Mathlib, propext, Quot.sound, Classical.choice or sorryAx. The checker is implemented using Lean. It compares 17 statements elaborated afresh and rejects a corrupted proof. [Seven statement controls](mutation.log) include reinserting the period clause in the new condition and deleting it from the old one. The [offline checker](check.py) also verifies the textual difference between the two definition bodies.

Of the 10,904 theorems, 9,625 have at least one proposition-valued outer premise and 131 have no outer parameters. In particular, the examples have no outer parameters. The general selection and reconstruction are conditional. Registering the statements records their hypotheses as part of the theorem. This does not establish the inference rules of the host logic.

The [historical ledger](historical.tsv) keeps 7,343 earlier statements separate. Its [2,435 open comparisons](signature-check.tsv) include 2,280 statements whose earlier types have axiom dependencies, 153 generated proposition equalities and two proof-search cases. This proof does not change those classifications.

## Verification

For the portable proof checks use Python 3 and the exact stock Lean build listed in [compiler.txt](compiler.txt). The first command checks the evidence offline. The remaining commands use stored terms without the project modules.

~~~sh
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B premises.py --lean /absolute/path/to/lean
python3 -B test_archives.py /absolute/path/to/lean
python3 -B mutation.py /absolute/path/to/lean
~~~

The [fresh build](fresh-build.log) recompiles the 19 new source modules against the earlier objects listed in [lean_path.txt](lean_path.txt). On the build machine run `python3 -B replay.py` to repeat that check. The [one-file source check](review/check.log) uses the same prerequisites and can be repeated with `sh lean.sh -s 131072 review/Unit.lean`. Earlier source directories are unnecessary for the packed kernel replay.
