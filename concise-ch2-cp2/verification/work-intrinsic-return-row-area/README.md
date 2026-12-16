# Two cubic readings from one contact relation

Start with [the row condition](prior/ReturnRowInput.lean) and [the observation rule](RowObservation.lean). The first is a hypothesis on a binary relation Q. The second defines a procedure for reading two tables at one mark. Both statements quantify over names and relations. Neither statement uses equality of names, a scalar field, a determinant, a power, a prescribed number of cuts or a numerical reading.

**The central result** is [rax_readings](RowAreaResults.lean). If Q satisfies the row condition, there is an admissible unit mark e at which the observation rule has exactly one pair of output predicates, in the sense of pointwise equivalence. Every cell of both predicates has a value, unique up to agreement of contact rows. Decoding the appropriate table recovers Q up to pointwise equivalence. At the same mark, repeating the procedure on that decoded relation gives exactly the original pair.

The observation rule specifies how a change acts on a comparison and how its output is read again. It has mathematical content. The proof supplies a response realizing the rule. A separate question is why the requirement to preserve the relationships of a state should compel this particular procedure. [rax_counter](RowAreaJoint.lean) shows the gap explicitly. Holding the linear exponent fixed during reconstruction preserves the links and reproduces both linear tables. Those tables fail this observation rule.

## Why the third power appears

Write h for the recovered Hermitian pairing, linear in the first argument. In these coordinates the two readings are

$$
K(x,y)=(1+h(x,y))^3,\qquad L(x,y)=\operatorname{inv}_0\big((1-h(x,y))^3\big).
$$

Here the reciprocal at zero is assigned the blank row. This convention makes the second table total. At a singular input no multiplicative inverse of zero is asserted.

1. **Determine the response.** Let $Z_{xy}$ change a point $v$. The test requires existence of outputs, transport of directional agreement in $x$, the identity at a blank first label, and $Q(Z_{xy}v,k)\leftrightarrow Q(v,Z_{yx}k)$ for all choices of outputs. [RowProbe](RowProbe.lean) shows that these conditions give $v+\alpha h(v,y)x$ on rows with one self-adjoint scalar $\alpha$. The identity still passes these tests.
2. **Fix the coefficient.** A cycle means two successive changes undo each other on a shared contact, as specified in [observe](RowObservation.lean). If $n$ undoes $e$ there, the change labelled by $n,e$ must take $e$ to the blank row. [rax_cycle and rax_force](RowAreaRule.lean) show that an appropriate cycle already exists and that this clause forces $\alpha=1$. The resulting map is $A(v)=v+h(v,y)x$. [RowMove](RowMove.lean) treats the regular and singular cases. [rax_identity](RowAreaJoint.lean) proves that the identity fails the cycle clause.
3. **Read a change against a fixed comparison.** [RowStep](RowStep.lean), [RowShear](RowShear.lean) and [raq_link](RowAreaBridge.lean) identify agreement under all the permitted tests of an ordered pair with equality of its oriented area. To read a change $T$ at $v$, seek $z$ such that $(z,k)$ agrees with $(Tv,Tk)$ for every $k$. If $T$ multiplies area by $q$, this reads $qv$. For $A$ the factor is $q=1+h(x,y)$.
4. **Read the displaced point.** The action in the rule reads $A$ at $Av$. Thus the returned map is $B(v)=qAv$. Its two columns contribute one factor of $q$ each, and $A$ contributes one. [raq_second](RowAreaRead.lean) proves that the reading of $B$ at $e$ gives $q^3$, including at $q=0$. The [cycle](RowAreaCycle.lean) identifies the opposite of $x$. The [backward reading](RowAreaBridge.lean) gives the partner table.

At $(e,e)$ the compact reading is therefore $2^3=8$. No numerical calibration was supplied. The number of strict contact cuts has an independent definition. Start with all names, intersect with a contact row, and count a step only if some remaining name is lost. [RowDepth](RowDepth.lean) realizes three steps and rules out a fourth. [rax_selection](RowAreaChoice.lean) compares the two observations with powers having separately variable counting rows. Both exponents must attain this maximum. For that comparison the cells $(e,e)$ and $(-e,e)$ suffice. The proof uses no classification by four families.

## What has been discharged

* [rax_raw](RowAreaResults.lean) proves existence and uniqueness of the pair for the selected mark without using the area formula or power evaluation. [RowAreaRigidity](RowAreaRigidity.lean) compares arbitrary admissible responses directly. The theorem does not establish uniqueness of the mark.
* [rax_input and rax_return](RowAreaReturn.lean) identify the row condition with existence of a solution and record the input, solution and recovery statements. For any proposition $P$, **rax_strength** proves that existence of a solution carrying a twofold record of $P$ is equivalent to the conjunction of the row condition and $P$. Recording preserves the work required to prove $P$.
* [rax_model](RowAreaModels.lean) is a closed existence theorem. It provides a particular inhabited example, even one where the older framed solution is impossible. For a given relation Q the row condition remains a premise. Deriving that condition and the choice of observation from the general return principle remains open. So do identification with the complete complex field, global geometric selection of the analytic compact dual and an absolute physical length scale.

## Scope and reproducibility

This separate extension contains 156 theorems and 24 definitions in 25 local modules. See the [printed statements](Inventory.md), [complete dependency index](proof-index.tsv) and [theorem premises](premises.tsv). The last table classifies the outer binders of each theorem using the Lean kernel. Of 10,652 theorems, 9,388 have at least one proposition-valued outer argument and 125 have no outer arguments at all. The other statements can quantify over data or types. Counting binders alone cannot determine the strength of the conclusions.

| Independent check | Submitted declarations | Theorems | Additional kernel recursors |
|---|---:|---:|---:|
| [Uniqueness at the mark](Rigidity.zip) | 530 | 399 | 8 |
| [Computation and return](Recovery.zip) | 849 | 670 | 9 |
| [Cumulative proof graph](audit.json.gz) | 13,534 | 10,652 | 107 |

The scopes overlap. Each replay starts with an empty Lean kernel environment at trust level zero. The checked graphs contain no axioms, quotient primitives, unsafe or partial declarations, Mathlib, propext, Quot.sound, Classical.choice or sorryAx. The two smaller graphs also exclude Nat, Bool and the closed model. Lean's type theory and kernel remain the checking foundation. The driver imports Lean to implement the checks.

The [independent replay](independent.log) checks five standalone statements against the proof data and tests all 10,652 theorem statements under the three recording procedures. The [negative controls](mutation.log) detect deletion of the period clause and weakening of the cycle clause. A deliberately corrupted proof is also rejected in each scope.

The [historical ledger](historical.tsv) retains 7,343 earlier statements. Of the [2,435 open comparisons](signature-check.tsv), the [historical type audit](history/type-audit.tsv) finds 2,280 whose statement types depend on axioms, 153 generated propositional equalities and two completeness comparisons. The historical files are evidence for comparison only. They are outside the axiom-free proof graph.

### Recheck an extracted copy

Use Python 3 and the Lean build in [compiler.txt](compiler.txt). The following commands require no upstream project modules.

~~~sh
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B premises.py --lean /absolute/path/to/lean
python3 -B test_archives.py /absolute/path/to/lean
python3 -B mutation.py /absolute/path/to/lean
~~~

For the [source rebuild](fresh-build.log), run **python3 -B replay.py** on the original machine. It compiles the 25 local modules in a fresh directory using the earlier build objects listed in [lean_path.txt](lean_path.txt) and compares the graph and checks with the saved evidence. The independent replay instead reads the archived proof terms. The historical source audit has its own build dependencies.
