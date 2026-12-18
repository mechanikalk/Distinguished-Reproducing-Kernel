# Testing the five inputs separately

Take the [normalized theorem](live/RHLiveCriterion.lean#L21) at the proposed mark $e$. Each row below satisfies the other four tests and fails the one named. The [finite checks](audit/test_live_inputs.py) evaluate these examples directly. Only the six-point result in the second row is also proved in Lean.

| Omitted test | Table | What fails |
|---|---|---|
| $Q(e,e)$ | The [64-point example](AGREEMENT-EXAMPLE.md) marked at the blank | The mark has no contacts. The composition law holds vacuously. |
| A live point that misses itself | The six-point example below | Every live point contacts itself, although the table has a blank and many missing entries. |
| Return a representative of every reading | The six-point example with the loop at $f$ removed | At reference $f$ the input $a$ reads positive, while both possible representatives on $A_f$ read negative. |
| A common live direction of agreement for each pair | The ten-point example below | A live point and the blank never agree at a live reference. There is no eligible joint reference for the composition law. |
| Equality of the two orders | The [64-point example](AGREEMENT-EXAMPLE.md) with its original mark | The forward implication holds. The reverse fails even when $k=d$. |

This tests deletion of one clause at a time. It does not establish minimality among all possible formulations or rule out a single principle implying several clauses together.

## Six points and two orders

The vertices are $0,e,a,b,f,g$. The blank $0$ is isolated. All others have loops. Put all edges on $\{e,a,b\}$, all edges on $\{f,g\}$ and the two cross edges $af,bg$. With the same order on both axes the matrix is

$$
\begin{pmatrix}
0&0&0&0&0&0\\
0&1&1&1&0&0\\
0&1&1&1&1&0\\
0&1&1&1&0&1\\
0&0&1&0&1&1\\
0&0&0&1&1&1
\end{pmatrix}.
$$

Each pair of live vertices shares a neighbor. Each live vertex also misses a live neighbor. Thus every pair, including a live vertex and the blank, agrees at some live reference. Every live direction is $\{0,k\}$. At $k$ a positive answer returns $k$ and a negative answer returns $0$. [Every path preserves the input row](live/RHLiveGraph.lean#L39) and [the identity comparison suffices](live/RHLiveGraph.lean#L68).

Every reference meeting $e$ belongs to the triangle. Starting with first input $e$, each represented second input gives [exactly the row of $e$](live/RHLiveOrder.lean#L21) as output. This proves [both implications](live/RHLiveOrder.lean#L48). There are six eligible triples of references.

Yet the only live references where $e$ and the blank agree are $f$ and $g$. They lie in different directions. [Lean proves](live/RHLiveClique.lean#L42) that the table has no normalized solution at $e$ and fails the earlier local test. The [independent calculation](audit/test_clique.py) also exhibits an offending return at each of $f$ and $g$.

Deleting the loop at $f$ leaves the directions at live points unchanged. The two orders still agree, and this time a live point misses itself. However $Q(a,f)$ is true while $Q(f,f)$ and $Q(0,f)$ are false. No return represents this reading.

## Ten points and no common reading with the blank

Use one blank and the nine ordered pairs $(i,u)$ of residues modulo three. The blank has no contacts. Put

$$
Q((i,u),(j,v))\quad\Longleftrightarrow\quad u+v+ij=0\pmod{3}.
$$

Mark $(0,0)$. It contacts itself, while $(0,1)$ contacts $(0,2)$ and misses itself. A live direction consists of the blank and the three points having a fixed first coordinate. Every live input has exactly one contact on each live direction. Consequently the blank and a live input cannot agree on any live direction.

For a fixed base, adding a residue to the second coordinate of every live point and subtracting it on the test side preserves the comparison. The intermediate shift needed for two identical steps exists since doubling permutes the residues modulo three. The executable test checks the full path and return formulas from the table, including all comparison probes. The composition test is vacuous because only the blank is silent at the mark, and the blank has no contacts.
