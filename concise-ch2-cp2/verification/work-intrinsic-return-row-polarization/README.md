# The internal complex line and comparison with another presentation

The starting condition is [rows Q](prior/ReturnRowInput.lean) on a binary contact relation. Two names are equal as rows when they give the same contact answer at every label. The input has geometric content. The proofs here do not derive that input from bare existence.

## What is internal

A unit mark $e$ and the blank row $o$ are obtained in the reconstruction. [The scalar tests](prior/TransportInput.lean) use only contacts and the mark. A complex row is the unit row or a row with no common contact with the unit. Among these rows, the real ones pass the exchange test on the two cells $(x,e)$ and $(e,x)$ under every common paired motion. These labels refer to this solution.

Fix a recovered quarter turn $i$ with $i^2=-1$. The relation $x=a+ib$ is a bijection **on rows** between the real pairs and the complex line. [Encoding, decoding and equality](PolarPairs.lean) work in both directions. The proofs use relations throughout, so no representative has to be chosen from an equivalence class. For real $a,b,c,d$, [addition and multiplication](PolarProduct.lean) and [reflection](PolarPairs.lean) have the following forms.

$$
\begin{aligned}
(a,b)+(c,d)&=(a+c,b+d),\\
(a,b)(c,d)&=(ac-bd,ad+bc),\\
(a,b)^*&=(a,-b).
\end{aligned}
$$

The minus sign in the product follows from applying the same quarter turn twice. These are equivalences of operation graphs. No external copy of the real or complex numbers occurs in the proofs.

## Where a comparison begins

The optional [comparison](PolarComparison.lean) takes an arbitrary type $Y$ with specified zero, one, addition, subtraction and multiplication. Its single extra mathematical requirement after fixing the mark and quarter turn is a relation $F$ giving an arithmetic correspondence of the **real** rows with $Y$. The definition requires coverage in both directions, agreement of row equality with equality in $Y$, the correct constants and compatibility with the three operations. It assumes no correspondence of complex rows.

The theorem constructs the relation $G$ by sending $a+ib$ to $(A,B)$ whenever $F(a,A)$ and $F(b,B)$. It proves coverage in both directions and preserves and reflects equality, addition, multiplication and conjugation. [Uniqueness](PolarUnique.lean) holds on the scalar line once the real correspondence and the image $(0,1)$ of $i$ are fixed. This is a conditional result inside Lean. It does not supply the real correspondence for a particular conventional presentation, or assert that the proof systems interpreting the two objects are equivalent.

The obstruction already occurs on the real line. The theorem `pz_real_gap` proves that no single reference with fixed operations admits such a correspondence for every model in the indicated class. The proof extends a hypothetical real correspondence in each of two examples and transfers the equation $r^3=1+1$. It would have to be both solvable and unsolvable on the same reference pairs.

## What a single table shows

The [unit columns](PolarScaling.lean) of the two readings have the same image, precisely the cubes. A scalar multiplier carries that image into itself exactly when it is a cube. Every nonzero such multiplier has an inverse preserving both images.

The [opposite readings](PolarTotals.lean) recover more. In the same unit column take $x$ and its opposite. Then

$$
 K(x,e)+K(-x,e)=(1+x)^3+(1-x)^3=2+6x^2 .
$$

The [expansion](PolarExpansion.lean) and [solution](PolarSolve.lean) hold on the recovered rows. Given any scalar $c$, the order gives $6\ne 0$ and the existing square-root theorem supplies $x$ with $x^2=(c-2)/6$. The same $c$ is $K(x,e)+\operatorname{inv}_0 L(x,e)$, where the reciprocal fixes the blank row. This description uses the addition already recovered from contacts.

[Three tests](PolarInput.lean) are phrased entirely in contacts and readings. Under the row condition the following statements are equivalent.

* Every sum at opposite inputs is itself a single reading in the unit column.
* Every complex row is a cube.
* Moving an output by the first half of any paired contact motion keeps it in the unit column's image.

For the last implication one moves the unit output to any nonblank scalar row. The blank row already occurs. This third condition asks about moving **output labels** at a fixed unit column. Exact preservation of comparisons when moving the inputs together is a different assertion. The new tests are conclusions or questions, never new premises of the recovery.

The [two inhabited examples](PolarWitness.lean) both recover $2$ as such a sum. In the first, neither column contains $2$ and scaling either image by $2$ fails. In the second, both columns contain $2$ and scaling by $2$ works. This shows the sharpness of two readings in the first example. It leaves full cube closure of the second example undecided here.

There is also a distinction between existence and a rule for choosing roots. [A nonidentity third root of unity](PolarPhase.lean) exists in every solution. If a unit-preserving multiplicative rule selected a cube root of each scalar, then $r(\zeta)^3=r(\zeta^3)=r(1)=1$ and $r(\zeta)^3=\zeta$ for this same $\zeta\ne 1$. [The impossibility proof](PolarReturn.lean) even allows a relation for the rule.

## Return and scope

[The joint theorem](PolarReturn.lean) starts from `rows Q`, reconstructs both readings and proves the scalar description before and after decoding the relation from the projective translations. It also supplies the statement along all finite recording chains. Recording a theorem with premises records the implication. It does not discharge the premises or justify Lean's inference rules.

## Proof inventory and audit

The extension consists of 38 theorems and nine definitions in 12 modules. [The inventory](Inventory.md) lists every new statement and the sizes of the overlapping dependency graphs. [The full index](proof-index.tsv) lists declarations, owners, types and recording status. [The premise inventory](premises.tsv) separates outer parameters from proposition-valued premises.

| Scope | Declarations | Theorems | Mathematical inputs |
|---|---:|---:|---|
| [Scalar calculation](Scalars.zip) | 746 | 579 | Row condition or its derived marks |
| [Recovery and comparison](Recovery.zip) | 885 | 675 | Includes the optional correspondence and the recording checks |
| [Full replay](independent.log) | 13,767 | 10,829 | Includes the earlier tower and inhabited examples |

The calculation and recovery archives overlap. The calculation keeps two prior transport theorems as separate roots. The recovery archive adds the second recording rule to the direct graph. Both exclude concrete model arithmetic, Nat and Bool. The full replay includes 107 additional kernel-generated recursors. All 13,720 predecessor declarations agree in name, owner, type, kind and dependency edges with the earlier inventory. The [fresh build](fresh-build.log) rebuilt the new modules against the earlier objects without changing those objects.

The [checker](kernel-check.txt) uses Lean to recheck stored proof terms in an initially empty kernel at trust level zero. The proof graph contains no axioms, quotient primitive, unsafe or partial declarations, Mathlib, propext, Quot.sound, Classical.choice or sorryAx. The checker compares 16 separately elaborated statements against the stored expressions. It rejects a corrupted proof. [Five further controls](mutation.log) change the period, matching, exchange, opposite input and output motion clauses. Each altered statement still elaborates and is rejected against the original proof data.

Of the 10,829 theorems, 9,555 have at least one proposition-valued outer premise and 130 have no outer parameters at all. These counts concern statement form. The examples in [pz_witness](PolarWitness.lean#L45) have no outer parameters. The [return theorem](PolarReturn.lean#L80) takes the row condition. The [comparison theorem](PolarComparison.lean#L75) takes a real correspondence as well as the recovered mark and quarter turn conditions. The [nonuniqueness result](PolarUnique.lean#L80) quantifies over proposed reference data without a proof premise.

The [historical inventory](historical.tsv) keeps all 7,343 historical statements separate. The [2,435 open comparisons](signature-check.tsv) consist of 2,280 statements with earlier axiom dependencies in their types, 153 generated proposition equalities and two proof-search cases. The present audit leaves their status unchanged. This work does not establish that bare return forces the row condition, that the scalar line is complete, or that the full physical or geometric solution is unique.

## Reproduction

After extraction, use Python 3 and the Lean build in [compiler.txt](compiler.txt). The checks below use the packed terms without any project modules installed.

~~~sh
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B premises.py --lean /absolute/path/to/lean
python3 -B test_archives.py /absolute/path/to/lean
python3 -B mutation.py /absolute/path/to/lean
~~~

On the build machine, `python3 -B replay.py` compiles the new modules against the prerequisites in [lean_path.txt](lean_path.txt) and compares the graph, replay program and logs. The archive includes the new sources, the earlier input definitions and the proof terms needed to recheck the full dependency graph. It omits the earlier build directories.
