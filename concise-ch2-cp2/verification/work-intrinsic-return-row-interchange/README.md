# Recovering the two operators from the contact relation

The [starting condition](InterInput.lean) no longer provides a symmetry carrying a specified transverse mark to the reference, or a commuting square for every required two-step motion. The [operator theorem](review/Interchange.lean#L2503) constructs a common pair of witnesses. In the arithmetic recovered on rows write them as

$$
D(a,b)=(b,a),\qquad P(x)=ix,\qquad i^2=-1 .
$$

They satisfy the earlier marked conditions together. On rows,

$$
D^2=I,\quad P^2=-I,\quad DP=PD,\quad
h(Dx,y)=h(x,Dy),\quad h(Px,y)=-h(x,Py).
$$

Thus the interchange is self-adjoint and the quarter-turn is skew-adjoint. Both preserve the same comparison. The [return theorem](review/Interchange.lean#L2538) gives a single solution with both actions on both tables. For either $T=D$ or $T=P$ it gives

$$
 K(Tx,Ty,z)\ \longleftrightarrow\ K(x,y,z),\qquad
 L(Tx,Ty,z)\ \longleftrightarrow\ L(x,y,z).
$$

The output label $z$ stays fixed. These are relational statements. Multiple names of a row are allowed. The proof gives no reason to assign one operator exclusively to one face of the duality.

## What changed

[Previously](prior/UnitInput.lean), six witnesses were specified together. These included a contact symmetry $D$ taking $f$ to $e$. For each axial destination reached by $H(e,i)$ and $H(i,a)$ the same $D$ had to admit a square $D(e,u),D(i,v),H(u,v)$.

The [five remaining witnesses](InterInput.lean) are a reference $e$, an exceptional row $o$, a transverse mark $f$, a shift $M$ and a distinguishing motion. The row of $f$ must be nonblank. Formally this is the negation of having no contacts. It follows immediately from the former turn condition. The requirement that $f$ contact nothing on the reference line stays in place.

The [equivalence](InterSelect.lean) holds for the very same relation $Q$. The [pointed equivalence](InterTables.lean) even keeps any given initial reference for the comparison with the preceding unscaled input. The normalized mark and other witnesses may change. In particular, the original distinguishing motion need not itself be the quarter-turn.

| Remaining input | Role in the proof |
|---|---|
| Symmetry of contacts and a total, onto shift preserving agreement along each live direction | Transport of comparisons and construction of addition |
| A nonblank transverse mark quiet on the reference axis | An independent direction |
| The shift alternative with local turns | A turn of the transverse direction onto the reference line |
| A paired motion with distinguishable readings | Nontrivial action and a distinction between the motion and its adjoint |
| Two-step reachability and the cyclic paths | Normalization, scalar roots and compatibility with adjoints |

Each local turn in the shift alternative is itself a symmetry of the entire table. Which symmetry is used may depend on the input. Deriving those witnesses, the shift and the remaining tests from a more primitive return requirement is open.

## Order of the argument

1. [Live transverse direction](InterLive.lean). The contact split and the paired motions force the exceptional row to be blank. In particular the proof can use the shift predecessor of $f$.
2. [A first symmetry](InterTurn.lean). A local turn moves that predecessor onto the axis. The moved transverse mark must meet an axial probe. A second turn brings the transverse direction onto the axis. Pulling the reference back gives a new mark on the transverse line.
3. [Normalization](InterNormalize.lean). Use the intermediate label of the two-step motion to the incoming contact. Pull this label back through the first symmetry. This construction uses no scalar arithmetic and imposes no commutation on that symmetry.
4. [Arithmetic](InterAlgebra.lean) and [vertical comparisons](InterVertical.lean). The earlier arithmetic arguments needed here are rechecked with the commuting squares deleted. The first symmetry respects addition and hence negation. The two axes therefore have a contact at the same sign of the unit. A difference of two scalars acting as zero on the live transverse mark forces equality of those scalars. The signed contact determines vertical readings by moving one factor through its adjoint.
5. [Comparison](InterFormula.lean) and [interchange](InterSwap.lean). Simultaneously swapping both coordinate pairs interchanges the two summands of $a c^*+b d^*$. Commutativity of addition suffices. Every paired motion acts on the coordinates compatibly with this swap. A single new turn now provides all old squares.
6. [Quarter-turn](InterPhase.lean). With those squares proved, the earlier field and quarter-turn theorems apply. The motion $x\mapsto ix$ closes the requisite cyclic paths. Its inverse is its adjoint and its negative. It can replace the distinguishing motion in the same marked witness that uses the interchange.
7. [Return](InterReturn.lean). The two tables recover the input on the decoded contact relation. The record includes both operator laws, the unit test and the proposition-reading rule along arbitrary finite chains. For a fixed relation and any proposition $Z$, a solution carrying a record of $Z$ exists exactly when the new starting condition and $Z$ both hold. Recording preserves the obligation to prove $Z$.

## Why the nonblank clause remains

The [four-label example](InterCounter.lean) has one blank label and three isolated loops. The shift interchanges the blank with the first loop. The paired motion cycles the three loops and fixes the blank. Every pair of labels is aligned. If the transverse mark may be blank, the remaining conditions hold, yet no choice of witnesses on this table satisfies the new input. [No solution of the specified kind exists there](InterModels.lean). This separates deletion of the nonblank test from replacing it by some other condition.

[Two inhabited examples](InterModels.lean) also satisfy the full reduced input and record its equivalence with the earlier condition. They differ on whether the compact table attains the doubled unit in the tested column. The underlying relation and scalar completion therefore remain undetermined. The separate [observation rule](prior/RowObservation.lean) still has mathematical content. The result does not select the analytic CH²/CP² pair from bare reproduction.

## Verification

The [unified file](review/Interchange.lean) compiled against the earlier development. It assembles all 231 local declarations from 16 modules, including 216 theorems. This count includes earlier arguments proved again under the reduced hypotheses. The [dependency inventory](Inventory.md) and [full index](proof-index.tsv) give the statements and scopes.

| Independent replay | Declarations | Theorems |
|---|---:|---:|
| [Transverse turn and normalization before arithmetic](Frame.zip) | 210 | 133 |
| [Restoration and the two equivalences](Interchange.zip) | 510 | 382 |
| [Both operators before either table](Operators.zip) | 700 | 563 |
| [Abstract recovery with both recording checks](Recovery.zip) | 1,165 | 923 |
| [Full replay including models](independent.log) | 14,117 | 11,120 |

The scopes overlap. The abstract replay includes an extra registration theorem. The full graph retains the 13,858 previous declarations, their statements, owners and dependency edges. The independent kernel starts empty at trust level zero and checks 107 additional recursors. The proof graph has no axiom declarations, Mathlib, quotient primitive, propext, Quot.sound, Classical.choice, sorryAx, unsafe or partial declarations. The checker uses Lean and its inference rules. All 18 standalone definitions were compared against freshly elaborated terms. The checker rejects a corrupted proof. The [statement controls](mutation.log) test changes to the definitions against the packed data.

The [premise audit](premises.tsv) finds 9,827 theorem types with at least one proposition-valued outer premise and 138 with no outer parameters. The operator and return theorems have the single mathematical hypothesis transverse Q. The examples and obstruction have no parameters. The full replay checks recording of every theorem under both solution predicates and paired recording at all finite depths under the earlier framed predicate. These are conditional proofs of membership. The audit does not derive Lean's inference rules from the datum.

The [historical ledger](historical.tsv) lists 7,343 statements. The [2,435 unresolved comparisons](signature-check.tsv) remain separate. Of those, 2,280 have axiom dependencies in their historical types, 153 concern generated proposition equalities and two concern proof search. The new proof makes no claim of discharging those statements.

### Reproduction

In the extracted full archive use Python 3 and the stock Lean build in [compiler.txt](compiler.txt). Replace the example executable path with that build. The first command checks the saved evidence offline. The others check packed proof data in temporary directories without project modules.

~~~sh
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B premises.py --lean /absolute/path/to/lean
python3 -B test_archives.py /absolute/path/to/lean
python3 -B mutation.py /absolute/path/to/lean
~~~

Each smaller archive runs with its own run.py, the same Lean version and the included terms. On the build machine the [fresh source check](fresh-build.log) can be repeated with **python3 -B replay.py**. This recompiles all 16 local modules against the earlier objects in [lean_path.txt](lean_path.txt). The local unified source check uses **sh lean.sh -s 131072 review/Interchange.lean**.
