# Gram remainder and window covariance: verified progress

Follow-up dated October 5, 2026. This continues [zero-state-path.md](zero-state-path.md).
The two paths now have concrete results: a stronger finite counting remainder,
a Lean Gram/projection proof, interval-certified examples of a useful remainder
bound, and a new all-mode arithmetic window certificate at **X = 2.1**.
There is no new unconditional zero proportion or proof of RH.

## 1. The retained off-axis term has coefficient eight

Keep the real symmetric tensor operator A and the same nested feature spaces
U ⊆ V ⊆ W as in the earlier note. Write M for total multiplicity, n for the
number of simple real labels, S = ||A||²_HS, and

\[
L_U=\sum_{\mathrm{pairs}}m_z\|(I-P_U)h_z\|^2,\qquad
L_V=\sum_{\mathrm{pairs}}m_z\|(I-P_V)h_z\|^2.
\]

Let r be the number of distinct multiple-real labels and k the number of
conjugate pairs. Finite feature independence gives dim U = r+k and
dim V − dim U = n. Independence is explicitly established in
[Lamzouri §2, before (2.14)](https://arxiv.org/html/2609.02882v2#S2);
it is not a new result of this exploration.

The stronger first-block calculation is

\[
\begin{aligned}
a_U-2\dim U={}&\sum_{\mathrm{multiple\ real}}(m_x-2)
 +2\sum_{\mathrm{pairs}}(m_z-1)\\
&+\sum_{\mathrm{simple\ real}}\|P_U f_x\|^2+2L_U.
\end{aligned}
\]

Here g_z ∈ U, ||g_z||² − ||h_z||² = 1, and
a_L = tr(P_V⊥ A) = −2L_V. Substitution in the exact flag identity gives

\[
\begin{aligned}
\Delta:=S-2M+n={}&\|A-(P_U+P_V)\|_{\rm HS}^2
 +2\sum_{\mathrm{multiple\ real}}(m_x-2)
 +4\sum_{\mathrm{pairs}}(m_z-1)\\
&+2\sum_{\mathrm{simple\ real}}\|P_Uf_x\|^2+4L_U+4L_V.
\end{aligned}
\]

Since L_U ≥ L_V, this proves

\[
\boxed{n\ge 2M-S+\|A-(P_U+P_V)\|_{\rm HS}^2+8L_V.}
\]

This strengthens our previous valid but weaker coefficient four. For one
isolated multiplicity-one conjugate pair, putting ell = ||h||² gives
Δ = 8 ell + 8 ell², so eight is sharp as ell tends to zero.
The gain retains losses already present in Lamzouri's proof; its practical
value depends on supplying quantitative bounds for the actual features.

**Status:** the flag algebra and the implication from the explicit block
hypotheses are checked in [FlagDefect.lean](FlagDefect.lean), theorem
`count_with_residual_and_double_leakage`. The Fourier construction and its
block-trace suppliers are analytic derivations here, not connected Lean proofs.

## 2. A compatible refinement of the real-feature spectral defect

Let P be the sum of the simple-real rank-one features, Q = A − P, and Q₋ the
spectral negative part of Q. This auxiliary Q is unrelated to the DRK generator.
Put

\[
D=\operatorname{tr}\Psi(G_{\rm simple}),\qquad
\Psi(t)=\begin{cases}(t-1)^2,&0\le t\le2,\\2t-3,&t\ge2.\end{cases}
\]

The [inspected stability draft](https://github.com/ainta/zeta-simple-zeros/blob/040c5e899e658aed7b56a2a87f501798fe10761d/paper/riemann.tex)
already retains D. Its finite lemma admits the following refinement.
Diagonalize P and write t_i = (Q₋)ᵢᵢ ≥ 0 in that basis. Dropping off-diagonal
squares, then applying the scalar minimum on the positive-eigenvalue coordinates,
gives

\[
\|P-Q_-\|_{\rm HS}^2+4\operatorname{tr}Q_-
\ge 2\operatorname{tr}P-n+D
 +4\operatorname{tr}(P_{\ker P}Q_-).
\]

Zero eigenvalues padded in the n-column Gram contribute
2·0 − 1 + Ψ(0) = 0; all kernel coordinates can retain the displayed
4t_i term. Also rank Q₊ ≤ u = dim U, and
||Q₊||² ≥ 4 tr Q₊ − 4u. Since Q₊Q₋ = 0 and tr(PQ₊) ≥ 0,

\[
S\ge4M-3n-4u+D+4\operatorname{tr}(P_{\ker P}Q_-).
\]

Now ran P ⊆ V and Q₋ + Q = Q₊ ≥ 0. Positivity of traces against projections
therefore gives

\[
\operatorname{tr}(P_{\ker P}Q_-)
\ge\operatorname{tr}(P_{V^\perp}Q_-)
\ge-\operatorname{tr}(P_{V^\perp}Q)=2L_V.
\]

Consequently,

\[
\boxed{\Delta\ge D+8L_V+2(M-n-2u)\ge D+8L_V.}
\]

The last excess is nonnegative because real multiple labels have multiplicity
at least two and conjugate pairs contribute at least two to M. This is a
separate inequality from the full operator-distance bound above: we have not
proved that its D can also be added to that operator-distance term.

**Status:** proved by the finite-dimensional calculation above; only its scalar
minimization is in Lean. This is a refinement of an existing stability method,
not an audited novelty claim or validation of the draft's arithmetic constants.
An independent [diagnostic script](combined_defect_diagnostics.py) checks the
combined bound, exact flag identity and intermediate negative-part inequalities
on 60 synthetic Fourier configurations, including empty families, multiple
labels, no-simple and no-pair cases. All pass; the largest full-identity error
is 2.56·10⁻¹³ and quadrature refinement changes the compared quantities by at
most 1.80·10⁻¹¹. These [results](combined-defect-diagnostics.json) are floating
checks of the derivation, separate from the interval certificates below.

## 3. Control the features omitted from a local Gram calculation

Partition the comparison features into local v⁰ and outside v¹. With the
conjugate-linear-first inner product convention, write

\[
G_V=\begin{pmatrix}A_0&B\\B^*&D_0\end{pmatrix},\quad
p=\langle v^0,h\rangle,\quad q=\langle v^1,h\rangle,
\]
\[
S_0=D_0-B^*A_0^{-1}B,\quad
c=q-B^*A_0^{-1}p,\quad
\ell_0=\|h\|^2-p^*A_0^{-1}p.
\]

For independent finite features the exact omission identity is

\[
\boxed{\ell_{\rm full}=\ell_0-c^*S_0^{-1}c.}
\]

S₀ is the Gram matrix of the **residualized** outside features. Using their
raw Gram D₀ in its place would give an invalid lower bound. Projection onto
fewer features alone supplies an upper bound on the full leakage.

For several target h's, the same calculation is
L = L₀ − C* S₀⁻¹ C. The weighted aggregate is tr(M_pair L), with the
diagonal multiplicity matrix M_pair. One can absorb its square root into C
and the targets. Our computed examples use multiplicity one.

The useful certificate uses an approximate solve Y. Set R = C − S₀Y. Exactly,

\[
C^*S_0^{-1}C=C^*Y+Y^*C-Y^*S_0Y+R^*S_0^{-1}R.
\]

If a verified κ > 0 satisfies S₀ ≥ κI, then

\[
\boxed{\operatorname{tr}L\ge
\operatorname{tr}(L_0-C^*Y-Y^*C+Y^*S_0Y)-\|R\|_F^2/\kappa.}
\]

Thus a small Gram eigenvalue penalizes only the solve error. It need not
multiply the entire coupling. A positive matrix lower bound J ≤ S₀ can
replace κI. For larger systems, let B₀ be the block diagonal of S₀; a
verified ||B₀⁻¹/²(S₀−B₀)B₀⁻¹/²|| ≤ r < 1 supplies J = (1−r)B₀.
Strongly coupled blocks should be merged before applying this estimate.

**Lean status:** [GramRemainder.lean](GramRemainder.lean) proves Gram quadratic
form = synthesized norm squared, existence of normal-equation solutions,
projection identification, the exact completed square and Schur value,
strict positivity iff the target is outside the span, and the implication
from full augmented Gram coercivity to actual projection leakage. It permits
dependent feature families for the normal equations. Explicit inverses,
block elimination and the approximate-solve certificate are not yet in Lean.

## 4. Interval examples and a limit that the method must respect

[gram_certificates.py](gram_certificates.py) computes analytic Gram entries
and verifies all final bounds with 256-bit Arb intervals. NumPy only proposes
a κ and fixed decimal Y; Arb LDL verifies S₀ − κI > 0 and encloses R.
All 12 configurations pass. No arithmetic zero data are used.

Two weights are tested: η² = 1 on [−1/2,1/2], and the normalized limiting
cosine weight cos(√2u)/(√2 sin(1/√2)) on that interval. The latter is the
unsmoothed limit used in Lemma 3.2, not its smooth admissible approximant.
For a fixed configuration it is legitimate for the finite Hilbert inequality;
we do not apply the arithmetic asymptotic lemma to it.

In the lattice examples, the real labels are −N,…,N and the one conjugate
pair is ±i/4. Local V₀ is span(g); all real labels are in the outside block.
The two-pair examples use pair centers −0.4 and 2.1 with imaginary parts
0.2 and 0.3, and eight specified irregular real labels.

| Configuration | Certified full leakage lower bound, rounded down | Naive κ-based lower bound, approximately |
| --- | ---: | ---: |
| Uniform, N = 4 | 0.03377480121060 | −14,406 |
| Uniform, N = 32 | 0.00470442033503 | −6,054,916 |
| Limiting cosine, N = 32 | 0.00392704333490 | −6,211,274 |
| Uniform, two pairs | 0.02878704808926 | −0.11534 |
| Limiting cosine, two pairs | 0.02607624534743 | −0.10028 |

The unrounded enclosures, exact direct/block identity checks and checks of
8L against the full counting slack are in [gram-certificates.json](gram-certificates.json).
These establish that the residual certificate works on the tested finite
features. They do not estimate the leakage of the arithmetic zeros.

There is also an exact warning against a universal local lower bound. With
uniform weight and pair ±ib, the integer real features are orthonormal.
Parity makes adding g irrelevant to projection of h, and

\[
\ell_N=\frac{2\sinh^2(\pi b)}{\pi^2}
\sum_{n>N}\frac{n^2}{(n^2+b^2)^2}\sim\frac{2\sinh^2(\pi b)}{\pi^2N}.
\]

For N ≥ 1, putting C_b = 2 sinh²(πb)/π² gives the rigorous bounds

\[
\frac{C_b}{(N+1)(1+b^2/(N+1)^2)^2}\le\ell_N\le\frac{C_b}{N}.
\]

Hence perfectly conditioned real-feature blocks can still drive full leakage
to zero as more features are included. In the local-span(g) partition,
S₀ = I − dd*/||g||² has a small eigenvalue of order N⁻³, but d*c = 0 and
S₀c = c. The difficult direction does not couple to this target; the
approximate-solve certificate captures that fact.

## 5. New arithmetic window and covariance evidence

The original window script, unchanged, now gives an **all-mode interval
certificate at X = 2.1**. This crosses log 8, adding the genuine norm-8
prime-power edge to the complete arithmetic packet 2,4,5,8.

It uses 384 low sine modes, explicit cross columns through 65536, 40 Gamma
terms and 256-bit Arb arithmetic. All 384 LDL pivots are positive after a
Schur margin 10⁻⁷ is subtracted. The first high-mode weight exceeds 1.04982
and the omitted weighted cross-column remainder is less than 4.304·10⁻⁷.
The minimum pivot exceeds 0.00429936; that is not an eigenvalue lower bound.
The all-mode conclusion uses the inherited analytic Schur/tail proof.

At X = 2.25, a floating probe with 512 low modes and 262144 cross columns
gives a positive sufficient Schur estimate about 1.474·10⁻⁷. This includes
norm 9 and is a concrete next certification target. At X = 2.5 the attempted
sufficient estimate remains inconclusive. A negative sufficient estimate
does not demonstrate a negative direction of the original form.

The faithful covariance calculation now covers 0 ≤ t ≤ 13.3, retaining
38850 Gaussian prime-ideal-power events through norm 984610. Doubling FFT
resolution changes the sampled covariance by at most 1.222·10⁻⁷. A refined
54-translate Gram matrix at spacing 0.25 has smallest eigenvalue about
8.461·10⁻⁵; the matrix change under refinement has operator norm 3.445·10⁻⁷.
These are floating diagnostics, not interval enclosures or all-time positivity.

Details, certificate, commands, hashes and 22 passing inherited regression
tests are in [window-evidence/README.md](window-evidence/README.md).

For packet radius 1/4, the inherited local orbit construction at X = 2.1
would match the arithmetic covariance for |t| < 1.6, extending |t| < 1.5
at X = 2. A new orbit was not synthesized here. Its local derivative
operator A_X,θ remains unidentified with the native denominator operator T_K.

## 6. Concrete next mathematical obligations

For the Lamzouri path, the useful finite result is n ≥ 2M − S + D + 8L_V.
For a fixed smooth admissible η, the arithmetic second moment gives
c_η = 2 − C_η and N = M:

\[
n\ge c_\eta N+D_\eta+8L_{V,\eta}-o_\eta(N).
\]

The paper permits c_η arbitrarily close to c₀ = 0.672500703679… through
smooth approximants. D and L depend on that same η. One must retain the
fixed-kernel approximation error when claiming an improved constant;
substituting the unsmoothed cosine kernel into the arithmetic lemma is not
justified by the finite certificates above.

A sufficient next target is an arithmetic estimate
D_η ≥ a n − b N − c L_{V,η} − o_η(N), with a < 1, c ≤ 8 and a c_η > b.
It gives n/N ≥ (c_η−b)/(1−a) + o_η(1). To beat c₀, this final ratio must
exceed c₀, including the approximation error in c_η. Equivalently, split into a case of
positive-density leakage and a complementary case with a real-feature
spacing defect. Finite strict positivity alone does not supply either
density estimate. Leakage vanishes for entirely real configurations;
if those zeros are also all simple, the desired conclusion already holds.

The practical contribution to develop is a verified Gram certificate that
handles all omitted features and can be fed actual analytic spacing/coupling
bounds. The exact finite method and its synthetic interval implementation
are now available. Full formal integration should next connect the existing
Fourier feature/trace proofs to `GramRemainder` and the stronger flag theorem.

For the faithful-window path, the sufficient global target is an unbounded
sequence of support widths with positivity of the same arithmetic form.
Its inherited local orbit bounds all have the common packet norm C_g(0);
each fixed time is then covered by a sufficiently large window. This would
bound the faithful covariance for all real times, and the source growth
theorem would force the zeros onto the critical line. No uniform positive
Schur margin is required. A single DRK realization additionally requires
the maintained kernel, pairing and action to be identified consistently.
Finite positivity does not by itself identify the continuation or the
native determinant. Extending X = 2.25 and replacing the fixed-packet
coarse tail estimates by width-dependent arithmetic bounds are concrete
steps toward that unbounded-width obligation.

There is a direct computational connection between the two explorations.
For a window form with low/high blocks
\(\begin{pmatrix}A&B\\B^*&D\end{pmatrix}\), take a finitely supported
approximate solve Y to DY = B*. If D ≥ J > 0, the same identity gives

\[
A-BD^{-1}B^*\succeq
A-BY-Y^*B^*+Y^*DY-R^*J^{-1}R,\qquad R=B^*-DY.
\]

The current window certificate bounds the entire high-block correction
using its diagonal weight lower bound. A finite-band solve could instead
apply that pessimistic bound only to R, with analytic bounds on every
remaining row of R. This is a concrete candidate improvement when the
first high-mode weight is small, as in the failing 384-mode split at X = 2.25.
It is an unimplemented extension, and its infinite tail still must be proved.

The common method does not identify the two underlying kernels. The
Lamzouri Gram uses its weighted Fourier pairing; the window Gram uses the
Gaussian arithmetic explicit-formula pairing. An isometric RKHS realization
preserves a supplied Gram matrix but does not establish a map between these
two pairings or supply the missing arithmetic estimate. A DRK identification
must preserve the same maintained kernel, measure and action.

## Reproduction and verification

Run the finite Gram certificate from the v2 root with:

```sh
PYTHONPATH=output/lamzouri-remainder/window-evidence/runtime python3 -B output/lamzouri-remainder/gram_certificates.py
```

The runtime is an isolated python-flint 0.8.0 installation. Both changed
Lean files pass standalone checks with warnings treated as errors and only
standard axioms. Their logs are `gram-remainder-check.log` and
`flag-defect-check.log`. The full repository command completed with exit 0:
67 check files, 837 theorem reports, and the exact algebra checks passed.
Its log is `gram-window-project-check.log`; the result, covered-file list,
concurrent checker additions outside that run, and artifact hashes are in
[gram-window-verification.json](gram-window-verification.json). These exploration files remain
outside the active Drk import graph, and imported manuscripts are unchanged.
