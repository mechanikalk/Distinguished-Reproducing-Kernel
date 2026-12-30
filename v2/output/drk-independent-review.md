# Independent review of *The Distinguished Reproducing Kernel*

**Recommendation — revise before submission.** Four fresh readers examined the current [manuscript](../papers/compact-dual-and-riemann/compact-dual-selection.tex) independently. None identified a fatal error in the central theorems as stated. Two readers independently challenged the breadth of the final open question. The strongest result for the opening is Theorem A.1.

| Review | Assessment |
|---|---|
| Foundations and selection | The quotient, the simultaneous witness in (S), addition via cancellation, exchange and calibration withstand scrutiny. Revise the claim about information lost over the complex numbers and the scope of uniqueness. |
| Stages and reconstruction | Minor revision. Both thresholds are sharp. The proof accounts for repeated names and requires no general cube-root operation. |
| Complex geometry and editorial presentation | Major revision to the framing. The metrics, adjoints, normalized measures, monomial norms and completeness argument check out. Put the sharp incidence theorem earlier. |
| Lean correspondence | Substantially accurate. Supply a reproducible version of the extension and distinguish the existential witness statement from the pointwise mathematical result. |

## 1. What two steps really buy

[Theorem 8.4](../papers/compact-dual-and-riemann/compact-dual-selection.tex#L1263) and [Theorem A.1](../papers/compact-dual-and-riemann/compact-dual-selection.tex#L1929) answer different questions. The latter keeps **every original input pair** available for interrogation. The step number limits the outputs retained.

| First stage | What becomes available |
|---|---|
| $U_0$ | The common singleton output identifies the unit row. |
| $U_1$ | The blank is recognizable as an input. The two full columns at $e$ and $8e$ distinguish scalar rows. The restricted trace still admits a swap changing contact. |
| $U_2$ | A retained label occurs over a pair and over no singleton. Its positions suffice to reconstruct $Q$ by Appendix A. The two skew-adjoint reciprocal multipliers also become available together. |
| $U_3$ | The blank occurs as an output. Asking which pairs return it gives exactly $h=-1$. |

The reciprocal factors satisfy $ab=1$ and $a\bar b=b\bar a=-1$. Thus $M_aM_b=I$ while $M_aM_b^*=M_bM_a^*=-I$. The mixed product is self-adjoint. The equivalence with the presence of a skew reciprocal pair applies to **generated stages**. For example, the collection $\{e,-e\}$ emits zero without containing such a pair.

The alternative test has a different witness. Its proof recovers the row classes before counting them, recovers lines by double disjointness, and uses the sum over distinct row classes to obtain contact. State near Theorem A.1 that §6 supplies the ordering convention. Transposing both tables preserves every unordered record, as explained [at the end of Appendix A](../papers/compact-dual-and-riemann/compact-dual-selection.tex#L2166). If both inputs are also confined to reached points, even their full history leaves the contact of off-axis names undetermined.

## 2. In the complex case the full history fills the scalar line

One reviewer found a consequence of the [peak recurrence](../papers/compact-dual-and-riemann/compact-dual-selection.tex#L1185), [closure](../papers/compact-dual-and-riemann/compact-dual-selection.tex#L1517) and [singleton formula](../papers/compact-dual-and-riemann/compact-dual-selection.tex#L1947). For the realization $F=\mathbb C$,
$$
H=\mathbb C e.
$$
Indeed $r_{n+1}=(1+r_n)^6\ge1+r_n$, hence $r_n/(1+r_n)$ tends to one. The singleton formula at the peaks puts $(1-p)^{-3}e$ in $H$ for every $|p|<1$.

For $|a|>1$, take a cube root $d$ of $1/a$ with largest real part among the three roots. Comparison with the other two rotations gives $\operatorname{Re}d\ge |d|/2$. Consequently
$$
|1-d|^2\le 1-|d|+|d|^2<1 .
$$
Taking $p=1-d$ puts $ae$ in $H$. For any $c\ne0$ choose a cube root $w$ of $c$ with nonpositive real part. Such a root exists since the three sum to zero. Then $|w-1|>1$, so $(w-1)e\in H$. Closure under comparison with $e$ gives $K((w-1)e,e)=ce\in H$. Zero belongs to $U_3$, and every reached point is scalar.

The full-history intersection in the [abstract](../papers/compact-dual-and-riemann/compact-dual-selection.tex#L61) therefore discards no paired outputs in this realization. Source order and emitting face are still erased. The second iterate has a finite maximum and genuinely restricts the output set. Lead with that stronger result. The argument for $H=\mathbb C e$ makes no claim about all fields in Theorem 1.1.

## 3. Exact joint return leaves room for different matching rules

Two independent reviewers questioned [the closing paragraph on uniqueness](../papers/compact-dual-and-riemann/compact-dual-selection.tex#L1870). Here is a strengthened version of their objection that preserves diagonal equality at **every** match.

Keep the stated $K,L$. For a compact source $x$ let $S_x$ be the matched sphere of squared radius $s_x=\rho(x)/(1+\rho(x))$. Define
$$
S'_x=\begin{cases}
S_x\cap(Fx\cup x^\perp),&0<\rho(x)<1,\\
S_x,&\text{otherwise}.
\end{cases}
$$
Use $\bigcup_{x\in U}S'_x$ for partner comparisons. Every retained match satisfies $L(u,u)=K(x,x)$. Both axes are recoverable from $Q$. The rule changes which exact matches are used and retains locality and monotonicity.

**Same generated stages.** For any collection containing $e$, a pairing involving a removed point lies in the pairing disk of the larger of the two original spheres. If the larger sphere has $s\ge1/2$ it is retained in full. Otherwise the full matched sphere of $e$ realizes that pairing. Thus all partner outputs on such a collection are preserved. Every generated stage contains $e$.

**Same return property.** Every nonzero source still admits perpendicular matched points, one on its axis and one on the perpendicular. The common singleton output is still $e$. The blank singleton gives only $e$, and a live reached singleton retains its nonunit compact diagonal. The partner inputs are in the open ball, so a blank on a pair still tests exactly $h=-1$. The §10 reconstruction works, and locality restores the successor formula on generated stages using this rule's own trace.

**Different record.** At $x=e/2$ the matched squared radius is $1/5$. The full sphere allows pairing $1/10$ and output $(1000/729)e$. The restricted sphere admits only pairings of modulus zero or $1/5$. For the same output a pairing $p$ must satisfy $(1-p)^3=(9/10)^3$, forcing $|p|^2=1/100$ or $271/100$. Neither is possible. The compact diagonal is $(125/64)e$. Thus the two singleton records differ.

This leaves Theorem 1.2 and the stipulated all-matches rule of §8 intact. The displayed joint-return identity alone cannot characterize that rule among all procedures definable from the recovered data. If the intended question concerns procedures giving the *same trace on every original pair*, state that explicitly. This example changes that trace.

A second distinction concerns the exponent. For algebraic joint return alone, the reviewer observed that powers $9,-9$ also work. With the original matching formula the first peak becomes $2^9$, so the second matched sphere is larger. The same shifts used in §8 produce $A^{-9},A^9$ with pairing $(\bar A/A)^9=-1$. This supplies the blank, and the §10 argument still recovers the contact relation. These powers fail the specified §6 area observation and are outside the normalized Hilbert spaces of §11.

## 4. Formal evidence and presentation

- In Theorem 1.3 qualify a global symmetry as one fixing output labels, as in [§9](../papers/compact-dual-and-riemann/compact-dual-selection.tex#L1463). Simultaneous conjugation of inputs and outputs preserves the graphs and stages while moving nonreal reached rows.
- State early that the compact formula is a coefficient in the chosen chart and that the analytic ball kernel is the restriction of the algebraic partner. Normalization means the constant coefficient function has norm one. The metric determinant helps motivate the column measurement.
- [Appendix B](../papers/compact-dual-and-riemann/compact-dual-selection.tex#L2263) correctly separates the final mathematical reconstruction of contact from the formal existence and source tests. [The exported adjoint result](drk-two-step/concise-ch2-cp2-rh/two-step/TraceAdjoints.lean#L111) produces witnesses satisfying the laws once a pair exists. Its proof uses the supplied pair, but the theorem statement does not assert the laws for every prescribed pair. Cite the pointwise lemmas or expose a universal corollary.
- Supply a pinned version of the extension. The first cited revision lacks the third-step module. Revision `0ad262952` contains it. Neither cited revision contains the six new Lean files and checker under [two-step](drk-two-step/concise-ch2-cp2-rh/two-step/README.md). Those files were untracked in the review worktree.
- The recorded general and full dependency counts match Appendix B at 3,578 and 6,817 for the original stage development, and 3,624 and 6,865 with the extension. The 291 earlier local entries agree, with 44 additions. The six local Lean sources match the staged copies.

**Review scope.** The four reviewers received no conversation history. This report combines their findings with independent checks of the two witness calculations, the ledger counts and the alternative matching construction. The review examined source and saved verification evidence. It did not run a fresh Lean kernel replay or assess priority against the literature. The manuscript was left unchanged.

Reviewed source SHA-256  `dcc94bc352f4666ec2c55613e1fa660913240536d83b2357c77ed6ce11676f09`
