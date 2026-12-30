# Finite trace closure on the recovered scalars

Starting at [the same two return equations and one contact](RHTraceSelection.lean#L95), Lean selects both cubic graphs and recovers an axis for scalar arithmetic. The graphs record the original input, the trace laws and the recording rule. The [closed example](RHTraceSelection.lean#L127) has no hypotheses. The [general theorem](RHTraceSelection.lean#L74) applies to every finite square matrix over a recovered axis, including size zero.

| Manuscript item | Lean result |
|---|---|
| 242 | [Newton's identities with sums of principal minors](RHTraceAlternating.lean#L57) |
| 243 | [The four initial equations](RHTraceAlternating.lean#L67) |
| 244 | [Cayley–Hamilton entry by entry](RHTraceCayley.lean#L52) and [the trace recurrence](RHTraceNewton.lean#L117) |
| 245 | [Two matrices with matching initial traces agree at every power](RHTraceNewton.lean#L125) |
| 246 | [Polynomial equations and controlled denominators](RHTraceNewton.lean#L139) |

## What is computed

For a square matrix $A$ on $N$ labels, let $p_m=\operatorname{tr}(A^{m+1})$. This uses zero-based indexing, so $p_0$ is the ordinary trace. Let $D_k$ be the degree $k$ coefficient from the row expansion of $\det(I-zA)$. Each row contributes its coordinate row at degree zero and its negative row of $A$ at degree one.

Two independent calculations connect these coefficients to the manuscript.

* [Horner evaluation](RHTraceCharacteristic.lean#L106) gives $\sum_{k=0}^N D_k x^{N-k}=\det(xI-A)$ by direct Laplace expansion, also at $x=0$.
* [Principal minors](RHTraceMinors.lean#L196) give $D_k=(-1)^k e_k$, where $e_k$ sums the determinants of all $k$-label principal submatrices. The [recursion](RHTraceMinors.lean#L136) keeps or skips each label. Moving an unchanged coordinate row to the front introduces precisely the sign from deleting its column. [These signs cancel](RHTraceMinors.lean#L108).

[The constant term is one](RHTraceDegree.lean#L36), and degrees above $N$ vanish. Changing the order of [the sums](RHTraceOrder.lean#L60) or [the rows and corresponding columns](RHTraceOrder.lean#L86) leaves the results unchanged. Arithmetic uses [predicates of scalar names](../trace-pivot/RHTracePivot.lean#L18), with equality defined by agreement of rows. The proof requires no simultaneous choice of representatives.

## Why the trace appears

Let $S_m(B)$ be the coefficient of degree $m$ when one row of $I-zA$ is replaced by the corresponding row of $B$, summed over all positions. Put $S_{-1}(B)=0$. The proof [expands $B(I-zA)$](RHTraceNewton.lean#L45) in two ways.

First, linearity yields $S_m(B)-S_{m-1}(BA)$. Second, expand each replacement in the rows of $I-zA$. A contribution $B_{ij}$ with $i\ne j$ repeats row $j$. [Alternation](RHTraceSeries.lean) and the [fixed row argument](RHTraceMix.lean#L67) cancel all of them. What remains is

$$
S_m(B)-S_{m-1}(BA)=D_m\operatorname{tr} B.
$$

Apply this identity repeatedly with $B=A$. [Marking one of the $m+1$ replaced rows](RHTraceDegree.lean#L101) also gives $S_m(A)=-(m+1)D_{m+1}$. Combining the two evaluations proves

$$
(m+1)D_{m+1}+\sum_{j=0}^m D_j p_{m-j}=0.
$$

For $m\ge N$, $D_{m+1}=0$ and $D_0=1$, so the only new trace is determined by the earlier ones. For the full matrix identity, use $B=E_{ji}$ in the same calculation. Now the marked determinant has [degree below $N$](RHTraceLabels.lean#L55) and the [trace extracts entry $(i,j)$](RHTraceCayley.lean#L37). Taking $m=N$ gives $\sum_{j=0}^N D_j A^{N-j}=0$.

## Denominators and proof scope

The [polynomial language](RHTracePolynomial.lean#L21) has only zero, one, variables, addition, subtraction and multiplication. The cleared equation at $k$ uses $D_1,\ldots,D_k$ and $p_0,\ldots,p_{k-1}$. Solving for $D_k$ only requires the inverse of the recovered numeral $k$, [proved nonzero](RHTraceRecurrence.lean#L34). For each later trace a [single integer polynomial](RHTracePolynomial.lean#L89) works for all matrices of size $N$ given their first $N$ coefficients and traces.

[The full conclusion](RHTraceSelection.lean#L29) includes the characteristic polynomial, principal minors, both recurrences, uniqueness and the polynomial statements. Newton's identities are proved for matrices before the [conditional sequence lemmas](RHTraceRecurrence.lean) are applied. No Hermitian assumption, diagonalization or identification with an external field is needed. The return equations still specify the evaluation and the results concern the recovered scalars.

## Verification

The [inventory](../verification/trace-closure/inventory.json) covers 113 source theorems, 27 definitions, a type abbreviation and one inductive type for polynomial expressions. All 142 source declarations have empty axiom reports. The [joint kernel replay](../verification/trace-closure/replay.txt) verified 16,691 declarations and 93 additional generated recursors, rejected a corrupted selection proof and checked 13,331 complete theorem recordings. These include the 13,217 previous statements, the new theorems and a compiler-generated auxiliary proof for matrix powers. The [totals](../verification/trace-closure/totals.json) list all additional dependencies, including the list operations and polynomial constructors.

The proof from a recovered axis was separately replayed with 900 declarations, including 601 theorems. It has no dependency on kernel selection or recording of propositions. The proof from the return equations has exactly the input of the previous selection theorem. The matrix identity was checked independently of Newton's identities and of the trace recurrence.

The [comparison table](../verification/trace-closure/comparisons.tsv) associates assertions 242–246 with the new theorems. The [full index](../verification/trace-closure/claims.tsv) now maps 195 of 198 assertions, including partial mappings. Items 174, 279 and 302 remain unmapped. An internal result does not certify every aspect of an external manuscript statement.

To check the saved evidence, the seven negative controls, the updated source comparison and 422 independent finite polynomial checks, run these from the package root. They do not launch Lean.

~~~sh
python3 -B trace-closure/replay_trace.py --inventory
python3 -B trace-closure/test_evidence.py
python3 -B trace-closure/check_scope.py
python3 -B trace-closure/check_coefficients.py
~~~

For a fresh kernel replay, run these sequentially. The first step can be omitted if the audited base is already built. The Lean guard uses one worker with a 9,536 MiB limit.

~~~sh
python3 -B audit/check_axisread.py
python3 -B trace-closure/replay_trace.py
python3 -B trace-closure/replay_trace.py --compare
~~~
