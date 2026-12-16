# Can exact retention and continued growth force a limiting row?

The [two examples](review/Orbit.lean#L1719) answer this question for a specific evolution and the existing definition of a history. Both examples preserve earlier entries, keep adding comparisons and pass the same thermal decay test at every represented scale. Both give readings arbitrarily close to the doubled unit from below. In one example the increasing inputs have no least upper bound among the fixed rows. In the other they have a least upper bound whose cube is the doubled unit. No step reaches it.

This is a separate extension of the coordinate development. The [input sentence](prior/CoordInput.lean) is unchanged. The [abstract theorem](review/Orbit.lean#L1225) has just one proof premise, `edgeReturn Q`. It constructs the two readings and proves the orbit results for both the original contact relation and the recovered relation. The [existence theorem](review/Orbit.lean#L1719) has no parameters or premises. Its concrete histories include the extra structure needed to interpret the earlier thermal test.

## What the readings determine

Write 0 and 1 for the recovered zero and unit, and 2 for the sum of two units. All equalities of scalars here are equalities of rows. At a positive fixed row $y$, read the two tables at opposite shifts in the unit column.

$$
t=y-1,\qquad u=1-y,\qquad a=K(t,1)=y^3,\qquad b=L(u,1)=1/a.
$$

I chose to test an evolution that balances the new reading against twice the old input. Lean proves that [either table gives the same step](review/Orbit.lean#L1006) for positive $x,y$.

$$
ya=2x\quad\Longleftrightarrow\quad y^4=2x\quad\Longleftrightarrow\quad (2x)b=y.
$$

There is no fourth root in the starting sentence. The proof uses the recovered arithmetic to obtain the successor and its uniqueness up to row agreement. The choice of this balance as the evolution remains a choice. Its necessity under bare reproduction has yet to be derived.

The [orbit](review/Orbit.lean#L58) is the least class containing the unit row and closed under the step. This definition uses induction over predicates and needs no external indexing set. The step is [onto](review/Orbit.lean#L167) and [preserves and reflects order](review/Orbit.lean#L191) on the positive line. The [orbit increases strictly](review/Orbit.lean#L419) and stays below 2. The forward and inverse maps both send upper bounds of the orbit to upper bounds. Hence a [least upper bound](review/Orbit.lean#L468) must be fixed, so it must satisfy $s^3=2$.

For two distinct inputs with successors in the interval from 1 to 2, let $A$ denote their positive separation and $B$ the corresponding separation of their successors. Factoring a difference of fourth powers gives [two bounds](review/Orbit.lean#L596). For a single step the [reading error](review/Orbit.lean#L1061) is controlled by the increment.

$$
2B\le A\le16B,\qquad x(2-a)=a(y-x),\qquad y-x<2-a<2(y-x).
$$

The comparisons require some care. When both inputs of a ratio move with the same positive target, the ratio becomes its [positive fourth root](review/Orbit.lean#L385). This [preserves and reflects comparisons](review/Orbit.lean#L405) between ratios. The [ratio itself stays equal](review/Orbit.lean#L1026) exactly when its two input rows agree. Retention of earlier numerical entries in a history keeps the original labels and their entries in place.

## Which limits exist?

The counting rows are generated internally. Two separate conditions avoid using a classical conversion of a negation to an existential witness.

| Conclusion | Necessary and sufficient conditions |
|---|---|
| [A least upper bound at s](review/Orbit.lean#L926) | The counting rows have no common upper bound, $s>0$ and $s^3=2$. |
| [An upper bound s with an iterate beyond every smaller fixed row](review/Orbit.lean#L939) | For every positive fixed row there is a larger counting row, $s>0$ and $s^3=2$. |
| [Arbitrarily small positive steps](review/Orbit.lean#L824) or [compact readings arbitrarily close to 2 from below](review/Orbit.lean#L1137) | For every positive fixed row there is a larger counting row. |

The [unit column test](review/Orbit.lean#L965) translates availability of the limiting value into a question about the tables. Once the stronger counting condition holds, the orbit has an approachable upper bound exactly when some input gives output 2 in either unit column. The two columns agree on this existence test. Approximating 2 by observations alone cannot supply that input.

## Thermal comparison and finite histories

The [thermal theorem](review/Orbit.lean#L1363) uses the earlier returning frame, the marked rows of its link relation and matching readings. At exponents 3 and 2, decay at every represented scale is equivalent both to arbitrarily small steps and to the reading test. More generally, for exponents $p,q$ with $q\ge1$, decay is equivalent to the reading test together with $q<p$. This theorem concerns the project's precise decay predicate. Deriving a physical temperature bound or an absolute length scale remains open.

A history here consists of finite stages in one fixed solution with the earlier `cu_history` properties. The histories eventually include every finite batch of labels. They do not assert that each finite stage is itself a solution. Given these history hypotheses, the [decay criterion](review/Orbit.lean#L1679) is equivalent to the following [persistence statement](review/Orbit.lean#L1645).

For every stage $n$ and fixed threshold $z<2$, there is a step with $z<a<2$ for which all six rows $x,y,t,u,a,b$ are new relative to that stage. They satisfy

$$
u<0<t<b<1<x<y<a<2.
$$

At one later stage the six labels are present together with 0, 1, 2 and every earlier label. They stay present at all subsequent stages. The two examples use the same tables for the history and for the readings within each solution. The first example also fails the least upper bound property for decidable predicates. The second supplies this particular limit, with no assertion of general completeness.

## What this says about internal scalars

We can name the fixed rows and scalar rows $\mathbb R_{Q,e}$ and $\mathbb C_{Q,e}$ within the theory. The two examples disagree on a sentence about multiplication, the unit and the fixed rows. A correspondence respecting the arithmetic and the fixed rows in both directions would transport a solution of $s^3=1+1$. Thus these examples already distinguish two possible scalar structures in a common language. No external real or complex field is needed to state the difference.

A separate comparison to another presentation can specify exactly which operations and relations a map respects. The earlier theorem `cq_transfer` transfers completeness given an arithmetic correspondence of the fixed rows. Constructing an external reference and proving such a correspondence carry their own obligations. This work establishes neither unique selection of the conventional complex field nor selection of the analytic compact dual. The open question here is which further property of the intended datum could force closure under such limits.

## Proof inventory and checks

The [unified proof](review/Orbit.lean) combines 24 source modules, 17 definitions and 112 theorems. The [local audit](review/check.log) reports empty axiom lists for all 129 names. The [inventory](Inventory.md), [statement index](proof-index.tsv) and [premise index](premises.tsv) distinguish an empty axiom list from a theorem with no hypotheses. Of 11,278 theorems, 9,974 have at least one proposition-valued outer premise and 142 have no outer parameters.

| Overlapping replay scopes | Declarations | Theorems |
|---|---:|---:|
| [Motion and fixed point](Motion.zip) | 547 | 424 |
| [Limit criteria](Limits.zip) | 616 | 484 |
| [Abstract recovery with registration](Recovery.zip) | 1,249 | 993 |
| [Thermal comparison and histories](History.zip) | 4,256 | 3,232 |
| [Full graph including the examples](independent.log) | 14,313 | 11,278 |

The full replay starts with an empty Lean kernel environment at trust level zero and checks 107 additional generated recursors. All 14,184 previous declarations retain their statements, owners and dependency edges. All 19 standalone definitions from successive versions match the packed proof data upon fresh elaboration. The abstract recovery archive includes one extra registration theorem beyond its direct dependency closure. It uses neither Nat nor Bool. Natural indices enter the history comparison.

The replay checks recording of each theorem under the specified solution predicates through arbitrary finite chains. Recording retains each theorem's hypotheses. The proof graph uses no Mathlib, declared axioms, quotient primitive, unsafe or partial declarations. In particular it uses none of propext, Classical.choice, Quot.sound or sorryAx. Lean's type theory and kernel rules remain the basis of verification. A recording theorem does not establish the soundness of those rules from the datum. The inspection programs use Lean metaprogramming and Python.

The checks include a corrupted proof, [nine input mutations](mutation.log) and [four changes to the evolution or its comparisons](challenge.log). The latter replace arguments in a definition while keeping its type, then require a dependent proof to fail in the kernel. The [historical ledger](historical.tsv) covers 7,343 prior statements. [2,435 comparisons remain open](signature-check.tsv), including 2,280 historical types with axiom dependencies, 153 generated proposition equalities and two further proof searches.

## Reproduction

Use Python 3 and the Lean build in [compiler.txt](compiler.txt). In the extracted full archive, the first command checks the saved evidence offline. The others use the exported proof data independently of project modules.

~~~sh
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B premises.py --lean /absolute/path/to/lean
python3 -B test_archives.py /absolute/path/to/lean
python3 -B mutation.py /absolute/path/to/lean
python3 -B challenge.py /absolute/path/to/lean
~~~

In any extracted smaller archive run `python3 -B run.py /absolute/path/to/lean`. The [fresh build](fresh-build.log) of the 24 local modules uses `python3 -B replay.py` on the build machine with the earlier project objects listed in [lean_path.txt](lean_path.txt). The combined source check uses `sh lean.sh -s 131072 review/Orbit.lean`.
