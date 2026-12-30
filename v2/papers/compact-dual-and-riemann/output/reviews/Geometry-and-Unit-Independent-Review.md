# Independent review of *The Reproduction of Geometry and Its Unit*

*From Incidence to a Reproducing Kernel and Back* · 33 pages · [Reviewed manuscript](../pdf/The-Reproduction-of-Geometry-and-Its-Unit.pdf)

**Recommendation — minor revision, subject to editorial evaluation of novelty.** A fresh AI referee read the manuscript and its LaTeX source without the project history, earlier reviews or Lean development. This report summarizes that review. The referee found no fatal mathematical gap in the main arguments. Historical priority, external references and formal proof verification were outside the review.

## The strongest result

A reader can recover the whole contact relation from a single binary table of occurrences. Find an output $k$ produced by some pair and by no singleton. For every original pair $x,y$, retain only the answer to “Does this pair produce $k$?” Theorem 11.1 shows how these answers determine $Q$ without knowing the numerical value of $k$.

Such an output first exists at the second replacement. The proof on pages 23–25 explains why it works. The corresponding finite set of allowed pairings has mean $-1$. That fact eliminates nontrivial multiplicative symmetries of the set and ultimately recovers level one by summing the points in each nonempty axis intersection. The one-step obstruction makes the threshold sharp. This mechanism merits a sentence in the introduction.

Two other results deserve emphasis alongside it.

- **Theorem 6.1, pages 8–9.** The return laws characterize level-one Hermitian incidence on $E(i)^2$, up to duplicate names for a row. The comparison group supplies multiplication. The proof constructs addition by projecting pairs and identifying translations. The allowed ordered fields $E$ have square roots of all positive elements.
- **Theorem 11.3, pages 26–28.** A competing pair with independently rescaled positive integer powers and the stated diagonal matching rule must have both scales equal to one and both exponents equal to three if the second records agree. The handling of empty matches and the argument over a general ordered field are strengths.

## Priorities for revision

### 1. Give the sharp chronology on pages 1 and 32

Section 11.1 proves that the common singleton output is $e$ for every record, including the initial one. The statement that step one suffices is true. The question in the introduction invites a sharper answer.

| Stage | What can first be seen |
| --- | --- |
| 0 | The chosen unit is the sole retained output. This follows directly from the initial filter $U_0=\{e\}$. |
| 1 | The first replacement reproduces $e$ while generating new points. The blank can be recognized as an input. |
| 2 | A pair can produce an output that no singleton produces. The record determines $Q$. |
| 3 | The blank first occurs as an output. This enables the separate reconstruction through the negative contact level. |

The original marks specify the set of possible units. The choice of $e$ enters the evaluation. What is striking is that the resulting outputs identify that very unit after replacement and erasure of numerical values.

### 2. Explain which operation selects the cubic on pages 1 and 10–13

Theorem 7.3 concerns a specified observation. Under the tests of Proposition 7.2, including calibration, the first column change $Z$ has determinant $q=1+h(x,y)$. The next map $B=qZ$ has determinant $q^3$ in dimension two. Section 7.4 motivates the second operation through an inverse differential. Giving that motivation a little earlier would help explain the exponent.

The end of Section 11.3 on page 25 shows that transposing both tables preserves the unordered record. The record recovers $Q$ and $e$. Applying the directed observation to them recovers the prescribed order of the two tables. A short qualification in the abstract would make this logical sequence clear.

### 3. State the analytic domains earlier

Definition 8.1 gives a point-valued algebraic comparison. Theorem 12.1 gives analytic reproducing kernels on the complex domains. The scalar return table on the entire plane has Gram matrix

$$
\begin{pmatrix}1&1\\1&0\end{pmatrix}
$$

at the blank and a unit. Its determinant is $-1$, so it cannot be a positive semidefinite kernel on that whole plane. Section 12 correctly uses the open ball for the analytic return kernel and an affine chart for the compact kernel on sections of $\mathcal O(3)$. The referee recommends bringing these domains into the opening. The analytic theorem itself requires no correction.

### 4. Clarify what a two-step record contains

Equation (11.1) retains every original input pair, including repeated points. Only the output is restricted to $U_n$. Even two replacements generally require an infinite table of incidences. Section 11.1 already explains why observations confined to reached inputs cannot reconstruct the full original plane.

In equation (13.1) on page 32, $T^{(2)}$ suffices to recover the prescribed kernel. Directly forming the successor of $U_n$ by union requires the full trace $T$ or at least the record $T^{(n+1)}$. A union of output sets restricted to $U_n$ cannot include the next new maximum. Alternatively, the reconstructed kernel can generate subsequent stages. The displayed equation correctly uses $T$.

## Smaller improvements

- **Page 28, Proposition 11.4.** State that the full unitary group acts on the partner argument while the source remains a parameter. The subgroup fixing the source would also preserve the singleton consisting of the normalized radial match, so this distinction matters.
- **Pages 25–27, Theorems 11.2–11.3.** Write the pullback of the record to the common set of names explicitly. For example, use $T_X^{(n)}(x,y,z)$ if and only if $\pi(z)\in T^{(n)}_{\pi(x),\pi(y)}$ in the first presentation, and use $\pi'$ in the second.
- **Pages 24–27.** Consider separating the finite-set reconstruction into its own lemma. For a nonempty finite $W\subset F^\times$ of mean $-1$, the relation $h(x,y)\in W$ determines level-one contact by the line and sum tests. This isolates the argument shared by Theorems 11.1 and 11.3.
- **Pages 16–17, Theorem 9.5.** Keep the heading and event table together. The referee found the skew-adjoint calculation sound, including the self-adjoint product $-I$.
- **Title and context.** The referee found the current title intelligible and suggested *Two-Step Recovery of Hermitian Incidence from Cubic Kernel Outputs* as a more technical alternative. A short comparison with earlier coordinatization results would make the contribution easier to place.

Reviewed PDF SHA-256  
`8a66367f166a90c8be86482043cf014d55ee38e760145ef3480927485be8b485`
