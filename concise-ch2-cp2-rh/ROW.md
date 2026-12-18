# Recovering both kernel faces from comparisons within each row

The input to [selection](row/RHRowSelection.lean#L23) is still `Concise.ContactInput.datum Q`. The theorem supplies an accepted pair of tables and works for every accepted pair. Imagine keeping one table $F$ and giving the outputs different names in each row. Retain just the ternary relation

$$
W(x,y,p)\quad\Longleftrightarrow\quad\exists z,\ F(x,y,z)\land F(x,p,z).
$$

Only the positions need common names. We have discarded the output labels, any way of comparing labels across different rows, the mark and the designation of the face.

**These data determine the equation and every admissible evaluation of both faces.** The [earlier proof](ANCHOR.md) used a comparison of arbitrary pairs of cells. The [new comparison](row/RHRowCompletion.lean#L22) reconstructs that information from $W$.

## The four comparisons

$$
E_W(x,y,u,v)\quad\Longleftrightarrow\quad
\exists p,q,\ W(x,y,p)\land W(p,x,q)\land W(q,p,v)\land W(v,q,u).
$$

Think of the five positions

$$
(x,y)\longrightarrow (x,p)\longrightarrow (q,p)
      \longrightarrow(q,v)\longrightarrow(u,v).
$$

The second and fourth moves compare columns. [Transposition](row/RHRowCompletion.lean#L26) takes outputs to their adjoints on both faces. Equalities in a column can therefore be read in a row. Each move preserves the output class.

For the converse, suppose the endpoints have a common output. Let $a,b$ be their pairings. Cubing may identify distinct inputs, so we cannot infer $a=b$. The [interpolation lemma](row/RHRowInterpolate.lean#L43) produces $p,q$ satisfying

$$
\langle x,p\rangle=\langle q,p\rangle=a,\qquad \langle q,v\rangle=b.
$$

If $a=0$ use $p=0$ and $q=u$. Otherwise take a normal $k$ to $v$ with nonzero self-pairing. If $\langle k,y\rangle\ne 0$, use $p=y$. If $k$ is orthogonal to $y$, [adjust $k$ along $y$](row/RHRowInterpolate.lean#L26) to obtain the first equality. This keeps its pairing with $k$ nonzero. Now adjust $u$ along $k$ to get $q$. This preserves the pairing with $v$. Hence every intermediate cell shares the original output. This proves [the equivalence](row/RHRowCompletion.lean#L71) including poles.

[Four moves are sometimes necessary](row/RHRowSharp.lean#L34). For a unit $e$ and its additive opposite $n$, the compact cells $(e,n),(n,e)$ are both zero. The partner cells $(e,e),(n,n)$ are both zero. On either face the rows at $e$ and $n$ have no common zero column. Three alternating moves would require one, and transposing the endpoints gives the same obstruction. Shorter paths can be padded by repetitions, and successive moves in the same direction collapse to one. This bound concerns paths of row and column coincidences. It is distinct from the order of the quarter-turn, and leaves the search for $p,q$ existential.

## What is unique

The [contact test](anchor/RHAnchorDetect.lean#L65) on $E_W$ returns the contacts of the retained face. The presence of a diagonal contact distinguishes the partner. Indeed [no compact row pattern coincides with any partner row pattern](row/RHRowClassify.lean#L32), even for different candidate inputs on the same points.

The recovered relation satisfies the original formal datum. After normalization its contact product gives the [single equation](RHShearClosure.lean#L25)

$$
a=(1+\langle x,y\rangle)^3 b.
$$

The forward evaluation sets $b$ to the unit. Away from a pole, the reverse evaluation sets $a$ to that same unit and replaces $x$ with its opposite. At a pole it returns the blank. [The unit and degree test](RHShearScale.lean#L46) excludes independent rescalings and alternative degree rows in the specified power construction.

The [classification theorem](row/RHRowClassify.lean#L45) quantifies over every binary relation $R$ on these points. The following are equivalent.

1. Some solution on $R$ shares the within-row comparisons of one corresponding face.
2. $R$ is pointwise equivalent to one of the two original contact presentations.
3. $R$ satisfies the formal datum and gives exactly the same accepted tables at every admissible unit.

In particular the first test does not presume the rival datum. A solution sharing those comparisons on one face shares them on both. The [recognition theorem](row/RHRowReturn.lean#L23) also treats an arbitrary $W$. Its reconstructed relation must satisfy the formal datum and its computed action must give back $W$ within each row.

The comparisons alone leave the output calibration free within the [admissible orbit](RHShearUnits.lean#L25). [One nonzero reading](row/RHRowSelection.lean#L51) recovers the unit row and both named tables. [Opposite units](anchor/RHAnchorCompare.lean#L90) explain why a zero reading alone cannot suffice. The [closed example](row/RHRowClassify.lean#L80) exhibits both distinct patterns, proves that each recovered relation satisfies the datum and gives both four-move obstructions in one solution.

## Four-point invariant

The [four-point result](row/RHRowPacket.lean#L24) is a separate consequence of the same formal input. Its dependency graph contains neither the observation rule nor the kernel selection theorem. For entries $a_{ij}$ of either signed form, let $P$ multiply successive entries around a closed walk. Then

$$
\frac{P(1,3,1,2,4,1)}{P(1,4,1,2,3,1)}
=\frac{a_{13}a_{24}}{a_{14}a_{23}}.
$$

The [raw calculation](row/RHRowCycle.lean#L73) cancels $a_{31},a_{12},a_{41}$ and keeps the denominator test explicit. Independent nonzero rescalings of the four lifts preserve the ratio. In the [normalized calculation](row/RHRowCycle.lean#L131) each visiting row occurs equally often in the numerator and denominator, so the diagonal factors cancel too. This version requires the visited edges and diagonals to be nonzero.

One positive spoke gauge centered at point 1 works for all three remaining edges simultaneously. In that gauge each chord has the [phase of its corresponding triangle](row/RHRowCycle.lean#L169). This is the internal comparison with [item 257](scope/row.tsv). It makes no claim of algebraic independence of the phase values.

## Verification and limits

The [new inventory](verification/row/inventory.tsv) has 24 theorems in eight modules. Its three definitions describe a four-move test, a three-move test and a five-edge closed walk. Each is independent of all theorem constants. The input predicate and the observation rule are unchanged. The only proposition input to each of `row_selection`, `row_depth`, `row_classify` and `row_packet` is the formal datum. The recognition theorem and the example are closed.

The [joint replay](verification/row/totals.json) checked 14,495 declarations, including 11,494 theorem statements, in a fresh trust-zero Lean kernel. Lean generated 89 additional recursors. The proof terms use no axiom declarations, proof holes or Mathlib. The [driver](audit/check_row.py) compares the statement and dependency records with the preceding [anchor inventory](ANCHOR.md), checks the actual applications on the recovered model, and rechecks the joint readback. The existence proof uses the internal model. The general selection results do not depend on that construction.

The [argument inventory](verification/row/occurrences.tsv) records 38,213 outer proposition arguments. Automatic matching on the two presentations supplies 13,191, and [direct inspection](verification/row/direct.tsv) verifies fourteen more motion and reproduction arguments. General theorems include conditional assertions about arbitrary objects. Recording such statements preserves their hypotheses. The foundational claim is limited to the checked proof terms in Lean's logic.

The [historical comparison](verification/row/claims.tsv) now links 141 of 198 named assertions to internal results. The remaining 57 lack a comparison. The count measures coverage, and the exact source status of each item remains separate. This package addresses selection from the formal input only.

To check the stored inventory and run the mutation tests without a Lean process, run

```sh
python3 -B audit/check_row.py --inventory
python3 -B audit/test_row.py
```

A fresh replay uses `python3 -B audit/check_row.py`. It uses a single worker under the 9,536 MiB guard, with the same pinned Lean toolchain as the preceding audit. Use `MODULAR_LEAN` to specify the matching executable when needed.
