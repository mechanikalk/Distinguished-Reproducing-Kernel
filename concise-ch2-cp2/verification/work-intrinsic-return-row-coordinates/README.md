# What the two tables tell us about the real line

The [new proof](review/Coordinates.lean#L503) gives a test for a missing least upper bound using either table. All the quantities in the test come from the contact relation and the recovered marks. The proof uses no external presentation of the real or complex numbers.

Take a positive real row $d$. Write $e$ for the recovered unit, $K,L$ for the two readings, and set

$$
S_d=\{x\text{ real}:0<x,\ x^3\le d\}.
$$

Here real means fixed by the recovered adjoint. The order is defined by increments that are nonzero squares of fixed rows. All equalities of scalar values mean agreement of entire rows. For every positive $d$,

$$
\begin{aligned}
  (\exists z\ K(z,e,d))
  &\iff (\exists z\ L(z,e,d))\\
  &\iff S_d\text{ has a least upper bound on the real line}\\
  &\iff \exists x>0,\quad x^3=d.
\end{aligned}
$$

[One solution](review/Coordinates.lean#L727) has no least upper bound for $S_{e+e}$. It is an inhabited and bounded set. Membership is decidable on the real rows and independent of the name of a row. Neither table produces the doubled unit in the unit column. [Another solution](review/Coordinates.lean#L752) has this least upper bound and both tables produce the doubled unit. The proofs of the two examples have no parameters. Passing this one test leaves completeness undecided.

## Why the test works

1. The earlier column calculation says that the columns have the same image, the cubes in the recovered complex line. For a positive $d$, [the modulus argument](review/Coordinates.lean#L315) converts any root $z$ to a positive one. The positive square root $u$ of $zz^*$ satisfies $(u^3)^2=d^2$, so $u^3=d$.
2. The [fourth root step](review/Coordinates.lean#L364) starts at any positive $x$. Two positive square roots give $y$ with $y^4=xd$. If $x^3<d$ then $x<y$ and $y^3<d$. If $x^3>d$ then $y<x$ and $y^3>d$.
3. Every upper bound is positive. A [least upper bound](review/Coordinates.lean#L464) cannot have cube below $d$ because the first step gives a larger member. It cannot have cube above $d$ because the second gives a smaller upper bound. Conversely any positive cube root is the greatest member. This argument uses neither limits nor an intermediate value theorem.

## Comparing foundations and comparing objects

An internal scalar name can be used without choosing an external reference. Write $\mathbb R_{Q,e}$ for the fixed rows and $\mathbb C_{Q,e}$ for the scalar rows. The recovered $i$ gives the ordinary pair formulas over $\mathbb R_{Q,e}$. The [joint theorem](review/Coordinates.lean#L689) carries this decomposition and the column test through return on the same solution.

The [comparison theorem](review/Coordinates.lean#L630) takes an arbitrary type with two constants and three operations. It tests a correspondence covering the real rows and the reference in both directions, matching equality, the constants, addition, subtraction and multiplication. It derives the correspondence of order, upper bounds and least upper bounds. In particular the full least upper bound property holds on one side exactly when it holds on the other. No field law for that reference is imported. The correspondence is a hypothesis of this comparison. The construction of the two solutions requires none.

[The first solution excludes every such arithmetic correspondence to a complete reference](review/Coordinates.lean#L710), using the order defined by nonzero square increments. This concerns its fixed real scalars. No claim is made here about an arbitrary abstract field map that forgets the adjoint. The second example supplies no identification with the usual complete complex field. A structural equivalence can be stated in a common theory without identifying the two foundations. Additional assumptions used to instantiate an external reference must be audited separately.

There is also a logical distinction. The [binary test](review/Coordinates.lean#L536) shows that suprema for all inhabited, bounded real predicates imply weak excluded middle, $\neg Z\lor\neg\neg Z$, for every proposition $Z$. Consider the zero row together with the unit row when $Z$ holds and compare the proposed supremum to zero. This argument uses an arbitrary predicate. The failure in the first example already concerns a decidable predicate. Neither form of completeness appears in the contact sentence.

## Reducing the starting condition

[The new sentence](CoordInput.lean) uses one shared label $p$ in place of the previously specified common phase motion and cyclic paths. Write $A=H^2$ and $B=J^2$ for the two steps of a paired motion at one destination. A second pair $V,W$ may depend on the destination. With arrows interpreted as relational steps, the test reads

$$
b=B e,\quad c=A b,\quad d=A p,\quad V b=p,\quad V c=d,\quad W d\not\sim e .
$$

The last expression means that the chosen output of $W$ differs from $e$ as a row. Both pairs act on the entire relation. The [phase construction](review/Coordinates.lean#L127) takes $V$ after $B$ at one active destination. All the trial compositions agree at $e$, and a proved rigidity property propagates this agreement to every row. [The cyclic paths follow](review/Coordinates.lean#L162). The common phase need not itself be the normalized quarter turn.

[Equivalence](review/Coordinates.lean#L247) holds for the same contact relation. This changes which witnesses must be provided. It does not justify the remaining simultaneous tests from bare preservation and growth. The transverse direction, shift, shared label, paired motion tests and the [observation rule](prior/TransportInput.lean) retain mathematical content. Selection of analytic CH²/CP² remains open.

The [recording theorem](review/Coordinates.lean#L249) states that a solution on $Q$ with a double record of $Z$ exists exactly when both the starting sentence on $Q$ and $Z$ hold. This keeps the truth obligation visible, including for the rules used to read a record.

## Evidence

The [combined source](review/Coordinates.lean) contains 46 theorems and 15 definitions in 832 lines. The [local inventory](Inventory.md) gives the checked statements and the [index](proof-index.tsv) gives the cumulative dependencies. The [premise audit](premises.tsv) finds 9,865 theorems with at least one proposition-valued outer premise and 140 with no outer parameters. The comparison hypothesis is explicit in cq_transfer. The only proof argument of cq_return is edgeReturn Q. The two model theorems are closed.

| Independent replay | Declarations | Theorems |
|---|---:|---:|
| [Forward phase recovery](Edge.zip) | 120 | 59 |
| [Order and the cubic test before reading the tables](Order.zip) | 542 | 417 |
| [Equivalence of the contact inputs](Selection.zip) | 525 | 392 |
| [Abstract recovery and both recording checks](Recovery.zip) | 1,272 | 1,006 |
| [Full graph with models](independent.log) | 14,184 | 11,166 |

The scopes overlap. The abstract archive adds one registration theorem. The independent replay starts with an empty kernel at trust level zero. It also generates and checks 107 recursors in the full run. The earlier 14,117 declarations, owners, statements and dependency edges are unchanged. The replay compares all 19 standalone input definitions with their freshly elaborated bodies. These 19 span several generations of the project. They are distinct from this extension's 15 local definitions. A corrupted proof and [nine statement mutations](mutation.log) were rejected.

The full replay verifies the proof terms and conditional registration of every theorem through the solution predicates. It uses no Mathlib, declared axioms, quotient primitive, unsafe or partial declarations in the proof graph. In particular there is no dependency on propext, Classical.choice, Quot.sound or sorryAx. Lean's underlying type theory, inference rules and kernel remain the basis of the check. The export and audit programs themselves use Lean metaprogramming and Python.

The [historical ledger](historical.tsv) covers 7,343 statements. The [2,435 open comparisons](signature-check.tsv) consist of 2,280 with historical axiom dependencies in their types, 153 generated proposition equalities, and two further proof searches. A replay of the present graph does not settle those comparisons.

## Rechecking

In the extracted full archive use Python 3 and the Lean build in [compiler.txt](compiler.txt). Supply the actual path of the Lean executable. The first command verifies the saved evidence offline. The other commands use the packed declarations without project modules.

~~~sh
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B premises.py --lean /absolute/path/to/lean
python3 -B test_archives.py /absolute/path/to/lean
python3 -B mutation.py /absolute/path/to/lean
~~~

For a smaller replay, extract any one of the four smaller archives and run `python3 -B run.py /absolute/path/to/lean` inside it. To repeat the [fresh build](fresh-build.log) of the ten new source modules on the build machine, run `python3 -B replay.py`. This last check requires the earlier project objects identified by [lean_path.txt](lean_path.txt). The [unified source check](review/check.log) uses `sh lean.sh -s 131072 review/Coordinates.lean`.
